import Parse.Text
import Parse.Fields

/-! Characterize both layouts without reference to the order of tests
    in the program. In the converse direction the digest itself resolves
    the apparent ambiguity, even when a name contains either separator. -/
open Aeneas Aeneas.Std parse_api
namespace B3sumVerify.Parse

def columns (bsd : Bool) (h s : String) :=
  if bsd then "BLAKE3 (" ++ s ++ ") = " ++ h else h ++ "  " ++ s

def lead (marked : Bool) := if marked then "\\" else ""

private theorem unmarked (line h s : String) (h1 : firstPair line = some (h,s)) :
    line = columns false h s := by
  unfold firstPair at h1
  obtain ⟨⟨a,b⟩,atSplit,reroute⟩ := Option.map_eq_some_iff.mp h1
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj reroute
  apply String.toList_injective
  simp only [columns,Bool.false_eq_true,↓reduceIte,String.toList_append,String.toList_ofList]
  exact joined _ _ _ _ atSplit

private theorem tagged (line h s : String)
    (h1 : ((tag line).bind lastPair).map Prod.swap = some (h,s)) :
    line = columns true h s := by
  obtain ⟨⟨p,q⟩,bound,flip⟩ := Option.map_eq_some_iff.mp h1
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj flip
  obtain ⟨t,left,right⟩ := Option.bind_eq_some_iff.mp bound
  obtain ⟨rest,mark,rfl⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨⟨a,b⟩,split,pair⟩ := Option.map_eq_some_iff.mp right
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
  have eq := congrArg List.reverse (joined _ _ _ _ split)
  simp only [String.toList_ofList,List.reverse_reverse,List.reverse_append] at eq
  apply String.toList_injective
  simp only [columns,↓reduceIte,String.toList_append,String.toList_ofList,
    (starts _ _ _).mp mark,eq,List.append_assoc]

private theorem getColumns (line h s : String) (sel : fields line = some (h,s)) :
    ∃ bsd, (cut line).getD line = columns bsd h s := by
  unfold fields at sel
  let t := (cut line).getD line
  change (((tag t).bind lastPair).map Prod.swap).or (firstPair t) = some (h,s) at sel
  cases res : ((tag t).bind lastPair).map Prod.swap with
  | none => rw [res] at sel; exact ⟨false,unmarked _ _ _ sel⟩
  | some pair =>
    rw [res] at sel
    change some pair = _ at sel
    rw [sel] at res; exact ⟨true,tagged _ _ _ res⟩

theorem segments (line h s : String) (sel : fields line = some (h,s)) :
    ∃ bsd, line = lead (cut line).isSome ++ columns bsd h s := by
  obtain ⟨bsd,eq⟩ := getColumns line h s sel
  refine ⟨bsd,?_⟩
  rw [← eq,cut]
  cases e : [Char.ofNat 92].isPrefixOf? line.toList with
  | none => simp [lead]
  | some xs =>
    apply String.toList_injective
    simpa only [Option.map_some,Option.isSome_some,lead,↓reduceIte,Option.getD_some,
      String.toList_append,String.toList_ofList,show "\\".toList = [Char.ofNat 92] by rfl] using (starts _ _ _).mp e

private theorem avoid {t : String} {c : Char} (xs : List Char)
    (h : ∀ rest, t.toList ≠ c :: rest) : (c :: xs).isPrefixOf? t.toList = none := by
  cases e : (c :: xs).isPrefixOf? t.toList with
  | none => rfl
  | some zs => exact False.elim (h (xs ++ zs) ((starts _ _ _).mp e))

private theorem head (key : Digest) (tail : String) (c : Char) (no : c ∉ (hexText key).toList) :
    ∀ rest, (hexText key ++ tail).toList ≠ c :: rest := by
  intro rest eq
  have len := width key
  rw [String.toList_append] at eq
  cases h : (hexText key).toList with
  | nil => simp [h] at len
  | cons x xs =>
    rw [h,List.cons_append] at eq
    exact no (by rw [h,(List.cons.inj eq).1]; simp)

private theorem bare (bsd : Bool) (key : Digest) (s : String) :
    cut (columns bsd (hexText key) s) = none := by
  cases bsd
  · simp only [columns,Bool.false_eq_true,↓reduceIte,String.append_assoc,cut]
    rw [avoid [] (head key _ _ (reserved key).2.2.1)]
    rfl
  · simp only [columns,↓reduceIte,cut,String.toList_append]
    rfl

theorem mark (flag bsd : Bool) (key : Digest) (s : String) :
    let t := columns bsd (hexText key) s
    cut (lead flag ++ t) = if flag then some t else none := by
  cases flag
  · simpa [lead] using bare bsd key s
  · simp only [lead,↓reduceIte,cut,String.toList_append]
    rw [show "\\".toList = [Char.ofNat 92] by rfl,(starts _ _ _).mpr rfl,Option.map_some,String.ofList_toList]

theorem recovered (flag bsd : Bool) (key : Digest) (s : String) :
    fields (lead flag ++ columns bsd (hexText key) s) = some (hexText key,s) := by
  let t := columns bsd (hexText key) s
  have restore : (cut (lead flag ++ t)).getD (lead flag ++ t) = t := by
    rw [show cut (lead flag ++ t) = _ from mark flag bsd key s]
    cases flag <;> simp [lead,t]
  unfold fields
  change (((tag _).bind lastPair).map Prod.swap).or _ = _
  rw [restore]
  unfold t
  cases bsd
  · have no : tag (columns false (hexText key) s) = none := by
      have start : ∀ ys, (hexText key ++ ("  " ++ s)).toList ≠ 'B' :: ys :=
        head key _ _ (reserved key).2.1
      simp only [tag,columns,Bool.false_eq_true,↓reduceIte,String.append_assoc]
      change (('B' :: "LAKE3 (".toList).isPrefixOf? _).map _ = _
      rw [avoid _ start]; rfl
    rw [no]
    change firstPair (columns false (hexText key) s) = _
    simp only [firstPair,columns,Bool.false_eq_true,↓reduceIte,String.toList_append]
    rw [show "  ".toList = [' ', ' '] by rfl,separate _ _ _ _ (reserved key).1,
      Option.map_some,String.ofList_toList,String.ofList_toList]
  · have yes : tag (columns true (hexText key) s) = some (s ++ ") = " ++ hexText key) := by
      simp only [tag,columns,↓reduceIte,String.append_assoc,String.toList_append]
      rw [(starts _ _ _).mpr rfl,Option.map_some,← String.toList_append,← String.toList_append,
        String.ofList_toList]
    have last : lastPair (s ++ ") = " ++ hexText key) = some (s,hexText key) := by
      simp only [lastPair,String.toList_append,List.reverse_append]
      have no : ' ' ∉ (hexText key).toList.reverse := by simpa using (reserved key).1
      rw [← List.append_assoc,show ") = ".toList.reverse = [' ', '=', ' ', ')'] by rfl,
        separate _ _ _ _ no,Option.map_some,List.reverse_reverse,List.reverse_reverse,
        String.ofList_toList,String.ofList_toList]
    rw [yes,Option.bind_some,last]; rfl
end B3sumVerify.Parse
