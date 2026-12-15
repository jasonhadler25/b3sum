import Contract

/-! Formal Lean 4 verification of `b3sum/src/outboard.rs` (Bao-tree pre-order
    Merkle outboard construction & C2SP root hashing) and `b3sum/src/args.rs`
    (`reject_duplicate`), against the independent top-down recursive C2SP
    `Blake3.leftCount` / `Blake3.parentNode` specification. -/
open Aeneas Aeneas.Std Result ControlFlow b3sum_api Checked
namespace B3sumVerify

/-! ### 1. CLI duplicate-flag guard (`src/args.rs`) -/

/-- **Theorem (`B3sumVerify.args_reject_duplicate_exact`):** `args::reject_duplicate`
    returns `Ok ()` when `seen = false` and `Err (Error.Msg _)` when `seen = true`. -/
theorem args_reject_duplicate_exact [rt : B3sumRuntime] (hh : HostContract rt)
    (flag : Str) (seen : Bool) :
    (seen = false → args.reject_duplicate flag seen = ok (.Ok ())) ∧
    (seen = true → ∃ msg : String, args.reject_duplicate flag seen = ok (.Err (.Msg msg))) := by
  refine ⟨fun hf => ?_, fun ht => ?_⟩
  · subst hf; simp only [args.reject_duplicate, Bool.false_eq_true, ↓reduceIte]
  · subst ht
    have hdisp : ∃ a, core.fmt.rt.Argument.new_display
        (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay) flag = ok a :=
      ⟨(), rfl⟩
    obtain ⟨a, ha⟩ := hdisp
    have hnew : ∃ a1, core.fmt.Arguments.new
        (Std.Array.make 49#usize [
          14#u8, 116#u8, 104#u8, 101#u8, 32#u8, 97#u8, 114#u8, 103#u8, 117#u8,
          109#u8, 101#u8, 110#u8, 116#u8, 32#u8, 39#u8, 192#u8, 31#u8, 39#u8,
          32#u8, 99#u8, 97#u8, 110#u8, 110#u8, 111#u8, 116#u8, 32#u8, 98#u8,
          101#u8, 32#u8, 117#u8, 115#u8, 101#u8, 100#u8, 32#u8, 109#u8, 117#u8,
          108#u8, 116#u8, 105#u8, 112#u8, 108#u8, 101#u8, 32#u8, 116#u8,
          105#u8, 109#u8, 101#u8, 115#u8, 0#u8
        ]) (Std.Array.make 1#usize [ a ]) = ok a1 := ⟨(), rfl⟩
    obtain ⟨a1, ha1⟩ := hnew
    obtain ⟨s, hs, _⟩ := hh.format_total a1
    refine ⟨s, ?_⟩
    simp only [args.reject_duplicate, ↓reduceIte, ha, ha1, alloc.fmt.format, hs,
               core.hint.must_use, bind_ok]

/-! ### 2. Independent top-down C2SP `Blake3.leftCount` Bao-tree specification -/

theorem leftCount_eq_pow2 {n r : Nat} (hlo : 2 ^ r < n) (hhi : n ≤ 2 ^ (r + 1)) :
    Blake3.leftCount n = 2 ^ r := by
  unfold Blake3.leftCount
  have hlog : (n - 1).log2 = r := by
    rw [Nat.log2_eq_iff (by omega)]
    exact ⟨by omega, by omega⟩
  rw [hlog]

/-- Independent top-down recursive C2SP Merkle chaining value over a non-empty
    list of 32-byte group leaf CVs, splitting every subtree at `Blake3.leftCount`. -/
def merkleCv (K : Vector Blake3.Word 8) (f : Blake3.Word) (leaves : List (List UInt8)) : List UInt8 :=
  if _h : leaves.length ≤ 1 then
    leaves.headD []
  else
    let m := Blake3.leftCount leaves.length
    c2spParentCvBytes K f (merkleCv K f (leaves.take m)) (merkleCv K f (leaves.drop m))
termination_by leaves.length
decreasing_by
  · simp only [List.length_take]
    have := Blake3.leftCount_lt leaves.length (by omega)
    omega
  · simp only [List.length_drop]
    have := Blake3.leftCount_pos leaves.length
    omega

/-- Independent top-down recursive Bao-tree pre-order outboard serialization:
    for each internal node splitting `leaves` at `m = Blake3.leftCount leaves.length`,
    emits `merkleCv L ++ merkleCv R` (64 bytes) followed by `baoPreOrder L` and `baoPreOrder R`. -/
def baoPreOrder (K : Vector Blake3.Word 8) (f : Blake3.Word) (leaves : List (List UInt8)) : List UInt8 :=
  if _h : leaves.length ≤ 1 then
    []
  else
    let m := Blake3.leftCount leaves.length
    let L := leaves.take m
    let R := leaves.drop m
    merkleCv K f L ++ merkleCv K f R ++ baoPreOrder K f L ++ baoPreOrder K f R
termination_by leaves.length
decreasing_by
  · simp only [List.length_take]
    have := Blake3.leftCount_lt leaves.length (by omega)
    omega
  · simp only [List.length_drop]
    have := Blake3.leftCount_pos leaves.length
    omega

/-- Independent C2SP root digest of `leaves` (`leaves.length ≥ 2`), combining the
    left `Blake3.leftCount` subtree CV and right subtree CV with `PARENT | ROOT`. -/
def merkleRoot (K : Vector Blake3.Word 8) (f : Blake3.Word) (leaves : List (List UInt8)) : List UInt8 :=
  let m := Blake3.leftCount leaves.length
  c2spRootBytesBytes K f (merkleCv K f (leaves.take m)) (merkleCv K f (leaves.drop m))

theorem merkleCv_singleton (K : Vector Blake3.Word 8) (f : Blake3.Word) (c : List UInt8) :
    merkleCv K f [c] = c := by
  rw [merkleCv]; simp

theorem merkleCv_split (K : Vector Blake3.Word 8) (f : Blake3.Word)
    {leaves : List (List UInt8)} {r : Nat}
    (hlo : 2 ^ r < leaves.length) (hhi : leaves.length ≤ 2 ^ (r + 1)) :
    merkleCv K f leaves =
      c2spParentCvBytes K f (merkleCv K f (leaves.take (2 ^ r))) (merkleCv K f (leaves.drop (2 ^ r))) := by
  have h2 : ¬ leaves.length ≤ 1 := by
    have := Nat.two_pow_pos r; omega
  rw [merkleCv, dite_eq_right h2, leftCount_eq_pow2 hlo hhi]

theorem baoPreOrder_le_one (K : Vector Blake3.Word 8) (f : Blake3.Word)
    {leaves : List (List UInt8)} (hle : leaves.length ≤ 1) :
    baoPreOrder K f leaves = [] := by
  rw [baoPreOrder, dite_eq_left hle]

theorem baoPreOrder_split (K : Vector Blake3.Word 8) (f : Blake3.Word)
    {leaves : List (List UInt8)} {r : Nat}
    (hlo : 2 ^ r < leaves.length) (hhi : leaves.length ≤ 2 ^ (r + 1)) :
    baoPreOrder K f leaves =
      merkleCv K f (leaves.take (2 ^ r)) ++ merkleCv K f (leaves.drop (2 ^ r)) ++
        baoPreOrder K f (leaves.take (2 ^ r)) ++ baoPreOrder K f (leaves.drop (2 ^ r)) := by
  have h2 : ¬ leaves.length ≤ 1 := by
    have := Nat.two_pow_pos r; omega
  rw [baoPreOrder, dite_eq_right h2, leftCount_eq_pow2 hlo hhi]

theorem merkleCv_length (K : Vector Blake3.Word 8) (f : Blake3.Word) :
    ∀ (leaves : List (List UInt8)),
      0 < leaves.length → (∀ x ∈ leaves, x.length = 32) →
      (merkleCv K f leaves).length = 32 := by
  intro leaves hpos hall
  by_cases hle : leaves.length ≤ 1
  · cases leaves with
    | nil => simp at hpos
    | cons c cs =>
      cases cs with
      | nil => rw [merkleCv_singleton]; exact hall c (by simp)
      | cons _ _ => simp at hle
  · rw [merkleCv, dite_eq_right hle]
    exact c2spParentCvBytes_length K f _ _

/-- **Theorem (`B3sumVerify.bao_preorder_length`):** For any non-empty sequence of
    32-byte group CVs, `baoPreOrder` has exact byte length `64 * (leaves.length - 1)`. -/
theorem bao_preorder_length (K : Vector Blake3.Word 8) (f : Blake3.Word) :
    ∀ (leaves : List (List UInt8)),
      0 < leaves.length → (∀ x ∈ leaves, x.length = 32) →
      (baoPreOrder K f leaves).length = 64 * (leaves.length - 1) := by
  intro leaves
  induction hn : leaves.length using Nat.strong_induction_on generalizing leaves with
  | _ n ih =>
    intro hpos hall
    by_cases hle : leaves.length ≤ 1
    · rw [baoPreOrder_le_one K f hle]; simp; omega
    · rw [baoPreOrder, dite_eq_right hle]
      set m := Blake3.leftCount leaves.length
      have hm_pos : 0 < m := Blake3.leftCount_pos _
      have hm_lt : m < leaves.length := Blake3.leftCount_lt _ (by omega)
      have hL_len : (leaves.take m).length = m := by rw [List.length_take]; omega
      have hR_len : (leaves.drop m).length = leaves.length - m := List.length_drop
      have hL_mem : ∀ x ∈ leaves.take m, x.length = 32 := fun x hx => hall x (List.mem_of_mem_take hx)
      have hR_mem : ∀ x ∈ leaves.drop m, x.length = 32 := fun x hx => hall x (List.mem_of_mem_drop hx)
      have hcvL := merkleCv_length K f (leaves.take m) (by omega) hL_mem
      have hcvR := merkleCv_length K f (leaves.drop m) (by omega) hR_mem
      have ihL := ih m (by omega) (leaves.take m) hL_len (by omega) hL_mem
      have ihR := ih (leaves.length - m) (by omega) (leaves.drop m) hR_len (by omega) hR_mem
      simp only [List.length_append, hcvL, hcvR, ihL, ihR]
      omega

private theorem mul_pow_succ (a r : Nat) : a * 2 ^ (r + 1) = (2 * a) * 2 ^ r := by
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (a * 2 ^ r) 2, ← Nat.mul_assoc]

private theorem add1_mul_pow (a r : Nat) : (2 * a + 1) * 2 ^ r = a * 2 ^ (r + 1) + 2 ^ r := by
  rw [Nat.add_mul, Nat.one_mul, ← mul_pow_succ]

/-! ### 3. Subtree leaf windows and `outboard::value` -/

/-- The slice of group leaves covered by node `(layer, index)` in a binary tree:
    `[index * 2^layer .. min((index + 1) * 2^layer, leaves.length))`. -/
def nodeLeaves (leaves : List (List UInt8)) (layer index : Nat) : List (List UInt8) :=
  (leaves.drop (index * 2 ^ layer)).take (2 ^ layer)

theorem nodeLeaves_take_half (leaves : List (List UInt8)) (r idx : Nat) :
    (nodeLeaves leaves (r + 1) idx).take (2 ^ r) = nodeLeaves leaves r (2 * idx) := by
  unfold nodeLeaves
  rw [List.take_take, show min (2 ^ r) (2 ^ (r + 1)) = 2 ^ r by
        rw [Nat.pow_succ]; exact Nat.min_eq_left (by omega), mul_pow_succ]

theorem nodeLeaves_drop_half (leaves : List (List UInt8)) (r idx : Nat) :
    (nodeLeaves leaves (r + 1) idx).drop (2 ^ r) = nodeLeaves leaves r (2 * idx + 1) := by
  unfold nodeLeaves
  rw [List.drop_take, List.drop_drop,
      show 2 ^ (r + 1) - 2 ^ r = 2 ^ r by rw [Nat.pow_succ]; omega, ← add1_mul_pow]

theorem nodeLeaves_right_empty (leaves : List (List UInt8)) (r idx : Nat)
    (hge : leaves.length ≤ (2 * idx + 1) * 2 ^ r) :
    nodeLeaves leaves (r + 1) idx = nodeLeaves leaves r (2 * idx) := by
  unfold nodeLeaves
  rw [mul_pow_succ]
  have hrem : (leaves.drop ((2 * idx) * 2 ^ r)).length ≤ 2 ^ r := by
    rw [List.length_drop]
    have : (2 * idx + 1) * 2 ^ r = (2 * idx) * 2 ^ r + 2 ^ r := by rw [Nat.add_mul, Nat.one_mul]
    have := Nat.two_pow_pos r
    omega
  have hrem2 : (leaves.drop ((2 * idx) * 2 ^ r)).length ≤ 2 ^ (r + 1) := by
    have := Nat.two_pow_pos r; rw [Nat.pow_succ]; omega
  rw [List.take_of_length_le hrem2, List.take_of_length_le hrem]

theorem nodeLeaves_zero_singleton (leaves : List (List UInt8)) (idx : Nat)
    (hlt : idx < leaves.length) :
    nodeLeaves leaves 0 idx = [leaves[idx]'hlt] := by
  unfold nodeLeaves
  simp only [Nat.pow_zero, Nat.mul_one]
  apply List.ext_getElem
  · simp; omega
  · intro j hj1 hj2
    have hj0 : j = 0 := by simp at hj2; omega
    subst hj0; simp

/-- **Theorem (`B3sumVerify.outboard_value_whole`):** For `j < layer.whole`,
    `outboard::value` returns `cvs[layer.at + j].value` identically in `dev` and `release`. -/
theorem outboard_value_whole [rt : B3sumRuntime] (hb : Blake3Contract rt)
    (cvs : S CoreCv) (layer : outboard.Layer) (j : Usize)
    (hj : j.val < layer.whole.val) (hbound : layer.at.val + j.val < cvs.val.length) :
    outboard.value cvs layer j = ok (cvs.val[layer.at.val + j.val]'hbound).value := by
  have hmax : layer.at.val + j.val ≤ Usize.max :=
    le_trans (Nat.le_of_lt hbound) cvs.property
  obtain ⟨idx, ⟨hidx_ok, hidx_w⟩, hidx_v⟩ := add_usize_both layer.at j hmax
  have hidx_lift : Std.lift (Std.Usize.wrapping_add layer.at j) = ok idx := congrArg ok hidx_w
  have hlt : j < layer.whole := hj
  have hget : Slice.index_usize cvs idx = ok (cvs.val[layer.at.val + j.val]'hbound) := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hidx_v,
               List.getElem?_eq_getElem hbound]
  simp only [outboard.value, hlt, ↓reduceIte, And.intro hidx_ok hidx_lift, hget,
             blake3_servil_core.throughput.Cv.as_bytes, hb.cv_as_bytes_exact, bind_ok]

/-- **Theorem (`B3sumVerify.outboard_value_last`):** For `layer.whole ≤ j`,
    `outboard::value` returns `layer.last.value` identically in `dev` and `release`. -/
theorem outboard_value_last [rt : B3sumRuntime] (hb : Blake3Contract rt)
    (cvs : S CoreCv) (layer : outboard.Layer) (j : Usize)
    (hj : layer.whole.val ≤ j.val) :
    outboard.value cvs layer j = ok layer.last.value := by
  have hnlt : ¬ (j < layer.whole) := by change ¬ (j.val < layer.whole.val); omega
  simp only [outboard.value, hnlt, ↓reduceIte,
             blake3_servil_core.throughput.LastCv.as_bytes, hb.last_cv_as_bytes_exact]

/-! ### 4. Layer pyramid invariant and Bao pre-order equivalence for `outboard::node` -/

/-- Valid bottom-up Bao layer pyramid over `leaves` (`leaves.length = whole0 + 1`,
    with `whole0 ≥ 1`, base subtree level `baseLevel`, and total message length `len`):
    for every layer `r < depth`, `layers[r]` locates the `whole0 / 2^r` complete
    `2^r`-group CVs in `cvs` and the right-edge `LastCv`, each matching C2SP `merkleCv`. -/
structure LayerPyramid (th : CoreTree) (baseLevel whole0 : Nat) (len : U64)
    (leaves : List (List UInt8)) (cvs : List CoreCv) (layers : List outboard.Layer)
    (depth : Nat) : Prop where
  depth_le : depth ≤ layers.length
  leaves_len : leaves.length = whole0 + 1
  leaves_32 : ∀ x ∈ leaves, x.length = 32
  whole_pos : 1 ≤ whole0
  layer_whole : ∀ r (hr : r < depth), (layers[r]'(by omega)).whole.val = whole0 / 2 ^ r
  layer_bounds : ∀ r (hr : r < depth),
    (layers[r]'(by omega)).at.val + (layers[r]'(by omega)).whole.val ≤ cvs.length
  layer_cvs : ∀ r (hr : r < depth) (j : Nat) (hj : j < (layers[r]'(by omega)).whole.val),
    ValidPlace (baseLevel + r) j ∧
    (cvs[(layers[r]'(by omega)).at.val + j]'(by have := layer_bounds r hr; omega)).place.val =
      placeNat (baseLevel + r) j ∧
    (cvs[(layers[r]'(by omega)).at.val + j]'(by have := layer_bounds r hr; omega)).value.val.map byte =
      merkleCv (thKey th) (thFlags th) (nodeLeaves leaves r j)
  layer_last_fc : ∀ r (hr : r < depth),
    (layers[r]'(by omega)).last.first_chunk.val =
      (layers[r]'(by omega)).whole.val * 2 ^ (baseLevel + r)
  layer_last_len : ∀ r (hr : r < depth),
    1024 * (layers[r]'(by omega)).whole.val * 2 ^ (baseLevel + r) +
      (layers[r]'(by omega)).last.len.val = len.val
  layer_last_cv : ∀ r (hr : r < depth),
    (layers[r]'(by omega)).last.value.val.map byte =
      merkleCv (thKey th) (thFlags th) (leaves.drop ((layers[r]'(by omega)).whole.val * 2 ^ r))

private theorem list_clone_u8 (xs : List U8) :
    List.clone core.clone.CloneU8.clone xs = ok ⟨xs, rfl⟩ := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    unfold List.clone List.mapM_with_length
    rw [show List.mapM_with_length core.clone.CloneU8.clone t = ok ⟨t, rfl⟩ from ih]
    simp [-bind_pure_comp, liftFun1, core.clone.impls.CloneU8.clone]; rfl

private theorem vec_extend_u8 (v : alloc.vec.Vec U8) (a : A U8 32#usize)
    (hroom : v.val.length + 32 ≤ Usize.max) :
    ∃ v' : alloc.vec.Vec U8,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v (Std.Array.to_slice a) = ok v' ∧
      v'.val = v.val ++ a.val := by
  have hlen : v.length + (Std.Array.to_slice a).length ≤ Usize.max := by
    simpa [alloc.vec.Vec.length, Slice.length, Std.Array.to_slice, a.property] using hroom
  refine ⟨alloc.vec.Vec.from (v.val ++ a.val) (by
    simp only [List.length_append, a.property]; exact hroom), ?_, alloc.vec.Vec.from_val _ _⟩
  unfold alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left hlen, list_clone_u8 (Std.Array.to_slice a).val]
  have hval : (Std.Array.to_slice a).val = a.val := Slice.from_val _ _
  simp [hval]

/-- **Theorem (`B3sumVerify.outboard_node_base`):** At `layer = 0`, `outboard::node`
    emits zero bytes and returns `out` unchanged. -/
theorem outboard_node_base [B3sumRuntime]
    (cvs : S CoreCv) (layers : S outboard.Layer) (index : Usize) (out : alloc.vec.Vec U8) :
    outboard.node cvs layers 0#usize index out = ok out := by
  rw [outboard.node]; simp

/-- Helper: `outboard::value` at `(r, j)` returns `merkleCv` of `nodeLeaves leaves r j`
    whenever `j ≤ layers[r].whole`! -/
private theorem layer_value_merkleCv [rt : B3sumRuntime] (hb : Blake3Contract rt)
    {th : CoreTree} {baseLevel whole0 : Nat} {len : U64}
    {leaves : List (List UInt8)} {cvs : S CoreCv} {layers : List outboard.Layer} {depth : Nat}
    (hp : LayerPyramid th baseLevel whole0 len leaves cvs.val layers depth)
    (r : Nat) (hr : r < depth) (j : Usize)
    (hj : j.val ≤ (layers[r]'(lt_of_lt_of_le hr hp.depth_le)).whole.val) :
    ∃ a : A U8 32#usize,
      outboard.value cvs (layers[r]'(lt_of_lt_of_le hr hp.depth_le)) j = ok a ∧
      a.val.map byte = merkleCv (thKey th) (thFlags th) (nodeLeaves leaves r j.val) := by
  set lay := layers[r]'(lt_of_lt_of_le hr hp.depth_le)
  by_cases hlt : j.val < lay.whole.val
  · have hbnd : lay.at.val + j.val < cvs.val.length := by
      have := hp.layer_bounds r hr; dsimp only [lay] at *; omega
    refine ⟨(cvs.val[lay.at.val + j.val]'hbnd).value, outboard_value_whole hb cvs lay j hlt hbnd, ?_⟩
    exact (hp.layer_cvs r hr j.val hlt).2.2
  · have heq : j.val = lay.whole.val := by omega
    refine ⟨lay.last.value, outboard_value_last hb cvs lay j (by omega), ?_⟩
    rw [heq]
    have hnl : nodeLeaves leaves r lay.whole.val = leaves.drop (lay.whole.val * 2 ^ r) := by
      unfold nodeLeaves
      apply List.take_of_length_le
      rw [List.length_drop, hp.leaves_len, hp.layer_whole r hr]
      have hdiv : whole0 < (whole0 / 2 ^ r + 1) * 2 ^ r := by
        have hlt_mod : whole0 % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
        have hdm := Nat.div_add_mod whole0 (2 ^ r)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (whole0 / 2 ^ r) (2 ^ r)]
        omega
      rw [Nat.add_mul, Nat.one_mul] at hdiv
      have := Nat.two_pow_pos r
      omega
    rw [hnl]
    exact hp.layer_last_cv r hr

/-- **Theorem (`B3sumVerify.outboard_node_eq_bao_preorder`):** For any valid
    `LayerPyramid` (with `2 * whole0 ≤ Usize.max`) and any node `(layer, index)`
    covering a non-empty subtree (`index * 2^layer < leaves.length`),
    `outboard::node` succeeds in both `dev` and `release` and appends the
    **exact recursive Bao-tree pre-order outboard**
    `baoPreOrder (thKey th) (thFlags th) (nodeLeaves leaves layer index)` to `out`! -/
theorem outboard_node_eq_bao_preorder [rt : B3sumRuntime] (hb : Blake3Contract rt)
    {th : CoreTree} {baseLevel whole0 : Nat} {len : U64}
    {leaves : List (List UInt8)} {cvs : S CoreCv} {layers : S outboard.Layer} {depth : Nat}
    (hp : LayerPyramid th baseLevel whole0 len leaves cvs.val layers.val depth)
    (h2w : 2 * whole0 ≤ Usize.max) :
    ∀ (layerNat : Nat) (layer index : Usize) (out : alloc.vec.Vec U8),
      layer.val = layerNat →
      layerNat ≤ depth →
      index.val * 2 ^ layerNat < leaves.length →
      out.val.length + (baoPreOrder (thKey th) (thFlags th) (nodeLeaves leaves layerNat index.val)).length ≤ Usize.max →
      ∃ out' : alloc.vec.Vec U8,
        outboard.node cvs layers layer index out = ok out' ∧
        out'.val.map byte =
          out.val.map byte ++ baoPreOrder (thKey th) (thFlags th) (nodeLeaves leaves layerNat index.val) := by
  intro layerNat
  induction layerNat with
  | zero =>
    intro layer index out hlv _ hcov _
    have h0 : layer = 0#usize := UScalar.eq_of_val_eq hlv
    subst h0
    have hlen1 : (nodeLeaves leaves 0 index.val).length = 1 := by
      rw [nodeLeaves_zero_singleton leaves index.val (by simpa using hcov)]; rfl
    refine ⟨out, outboard_node_base cvs layers index out, ?_⟩
    rw [baoPreOrder_le_one _ _ (by omega), List.append_nil]
  | succ r ih =>
    intro layer index out hlv hle hcov hroom
    have hne0 : layer ≠ 0#usize := by
      intro h; have : layer.val = 0 := congrArg UScalar.val h; omega
    have h2idx_le_w : 2 * index.val ≤ whole0 := by
      have hpow2 : 2 ≤ 2 ^ (r + 1) := by
        rw [Nat.pow_succ]; have := Nat.two_pow_pos r; omega
      have hmul : 2 * index.val ≤ index.val * 2 ^ (r + 1) := by
        rw [Nat.mul_comm 2 index.val]; exact Nat.mul_le_mul_left _ hpow2
      rw [hp.leaves_len] at hcov; omega
    have h2max : 2 * index.val + 1 ≤ Usize.max := by
      have := hp.whole_pos; omega
    obtain ⟨ru, ⟨hru_ok, hru_w⟩, hru_v⟩ := sub_usize_both layer 1#usize (by change 1 ≤ layer.val; omega)
    have hru_nat : ru.val = r := by simpa [hlv] using hru_v
    have hru_lift : Std.lift (Std.Usize.wrapping_sub layer 1#usize) = ok ru := congrArg ok hru_w
    have hr_lt : r < depth := by omega
    have hr_len : r < layers.val.length := lt_of_lt_of_le hr_lt hp.depth_le
    set below := layers.val[r]'hr_len
    have hget : Slice.index_usize layers ru = ok below := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hru_nat,
                 List.getElem?_eq_getElem hr_len, below]
    obtain ⟨i1, ⟨hi1_ok, hi1_w⟩, hi1_v⟩ :=
      mul_usize_both 2#usize index (by change 2 * index.val ≤ Usize.max; omega)
    have hi1_nat : i1.val = 2 * index.val := by simpa using hi1_v
    have hi1_lift : Std.lift (Std.Usize.wrapping_mul 2#usize index) = ok i1 := congrArg ok hi1_w
    obtain ⟨i2, ⟨hi2_ok, hi2_w⟩, hi2_v⟩ :=
      add_usize_both i1 1#usize (by change i1.val + 1 ≤ Usize.max; omega)
    have hi2_nat : i2.val = 2 * index.val + 1 := by simpa [hi1_nat] using hi2_v
    have hi2_lift : Std.lift (Std.Usize.wrapping_add i1 1#usize) = ok i2 := congrArg ok hi2_w
    have hbelow_whole : below.whole.val = whole0 / 2 ^ r := hp.layer_whole r hr_lt
    by_cases hskip : below.whole.val < i2.val
    · -- Right child is empty: pass-through to `(r, 2 * index)`
      have hge_len : leaves.length ≤ (2 * index.val + 1) * 2 ^ r := by
        rw [hp.leaves_len]
        have hlt_mod : whole0 % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
        have hdm := Nat.div_add_mod whole0 (2 ^ r)
        have hle1 : whole0 / 2 ^ r + 1 ≤ 2 * index.val + 1 := by omega
        have hmul : (whole0 / 2 ^ r + 1) * 2 ^ r ≤ (2 * index.val + 1) * 2 ^ r :=
          Nat.mul_le_mul_right _ hle1
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (whole0 / 2 ^ r) (2 ^ r)] at hmul
        omega
      have hnl_eq : nodeLeaves leaves (r + 1) index.val = nodeLeaves leaves r (2 * index.val) :=
        nodeLeaves_right_empty leaves r index.val hge_len
      have hcov1 : i1.val * 2 ^ r < leaves.length := by
        rw [hi1_nat, ← mul_pow_succ]; exact hcov
      obtain ⟨out', hout'_ok, hout'_bytes⟩ :=
        ih ru i1 out hru_nat (by omega) hcov1 (by rw [hi1_nat, ← hnl_eq]; exact hroom)
      refine ⟨out', ?_, by rw [hout'_bytes, hi1_nat, hnl_eq]⟩
      rw [outboard.node]
      have hgt : i2 > below.whole := hskip
      simp only [hne0, ↓reduceIte, Std.lift, And.intro hru_ok hru_w, hget,
                 And.intro hi1_ok hi1_w, And.intro hi2_ok hi2_w, hgt, bind_ok]
      exact hout'_ok
    · -- Both children non-empty: emit 64-byte `(L, R)` then recurse on `L` and `R`
      have hle_below : i2.val ≤ below.whole.val := by omega
      have hsplit_lt : (2 * index.val + 1) * 2 ^ r < leaves.length := by
        rw [hp.leaves_len]
        have hdm := Nat.div_add_mod whole0 (2 ^ r)
        have hmul : (2 * index.val + 1) * 2 ^ r ≤ (whole0 / 2 ^ r) * 2 ^ r :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.mul_comm (whole0 / 2 ^ r) (2 ^ r)] at hmul
        omega
      have hnl_len_lo : 2 ^ r < (nodeLeaves leaves (r + 1) index.val).length := by
        unfold nodeLeaves
        rw [List.length_take, List.length_drop]
        have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
        have hmul := add1_mul_pow index.val r
        have hpos_r := Nat.two_pow_pos r
        omega
      have hnl_len_hi : (nodeLeaves leaves (r + 1) index.val).length ≤ 2 ^ (r + 1) := by
        unfold nodeLeaves; rw [List.length_take]; exact Nat.min_le_left _ _
      have hbao_eq := baoPreOrder_split (thKey th) (thFlags th) hnl_len_lo hnl_len_hi
      rw [nodeLeaves_take_half, nodeLeaves_drop_half] at hbao_eq
      obtain ⟨aL, haL_ok, haL_bytes⟩ :=
        layer_value_merkleCv hb hp r hr_lt i1 (by dsimp only [below] at hle_below; rw [hi1_nat]; omega)
      obtain ⟨aR, haR_ok, haR_bytes⟩ :=
        layer_value_merkleCv hb hp r hr_lt i2 hle_below
      have haL32 : aL.val.length = 32 := aL.property
      have haR32 : aR.val.length = 32 := aR.property
      have hlen_bao : (baoPreOrder (thKey th) (thFlags th) (nodeLeaves leaves (r + 1) index.val)).length =
          32 + 32 + (baoPreOrder (thKey th) (thFlags th) (nodeLeaves leaves r (2 * index.val))).length +
            (baoPreOrder (thKey th) (thFlags th) (nodeLeaves leaves r (2 * index.val + 1))).length := by
        rw [hbao_eq]
        have hLlen : (merkleCv (thKey th) (thFlags th) (nodeLeaves leaves r (2 * index.val))).length = 32 := by
          rw [← hi1_nat, ← haL_bytes, List.length_map, haL32]
        have hRlen : (merkleCv (thKey th) (thFlags th) (nodeLeaves leaves r (2 * index.val + 1))).length = 32 := by
          rw [← hi2_nat, ← haR_bytes, List.length_map, haR32]
        simp only [List.length_append, hLlen, hRlen]
      obtain ⟨out1, hout1_ok, hout1_val⟩ := vec_extend_u8 out aL (by omega)
      obtain ⟨out2, hout2_ok, hout2_val⟩ :=
        vec_extend_u8 out1 aR (by rw [hout1_val, List.length_append, haL32]; omega)
      have hcovL : i1.val * 2 ^ r < leaves.length := by
        rw [hi1_nat, ← mul_pow_succ]; exact hcov
      have hcovR : i2.val * 2 ^ r < leaves.length := by rw [hi2_nat]; exact hsplit_lt
      have hroomL : out2.val.length +
          (baoPreOrder (thKey th) (thFlags th) (nodeLeaves leaves r i1.val)).length ≤ Usize.max := by
        rw [hout2_val, hout1_val, List.length_append, List.length_append, haL32, haR32, hi1_nat]
        omega
      obtain ⟨out3, hout3_ok, hout3_bytes⟩ := ih ru i1 out2 hru_nat (by omega) hcovL hroomL
      have hout3_len : out3.val.length = out2.val.length +
          (baoPreOrder (thKey th) (thFlags th) (nodeLeaves leaves r (2 * index.val))).length := by
        have hm := congrArg List.length hout3_bytes
        simp only [List.length_map, List.length_append, hi1_nat] at hm
        exact hm
      have hroomR : out3.val.length +
          (baoPreOrder (thKey th) (thFlags th) (nodeLeaves leaves r i2.val)).length ≤ Usize.max := by
        rw [hout3_len, hout2_val, hout1_val, List.length_append, List.length_append,
            haL32, haR32, hi2_nat]
        omega
      obtain ⟨out4, hout4_ok, hout4_bytes⟩ := ih ru i2 out3 hru_nat (by omega) hcovR hroomR
      refine ⟨out4, ?_, ?_⟩
      · rw [outboard.node]
        have hngt : ¬ (i2 > below.whole) := by change ¬ (below.whole.val < i2.val); omega
        simp only [hne0, ↓reduceIte, Std.lift, And.intro hru_ok hru_w, hget,
                   And.intro hi1_ok hi1_w, And.intro hi2_ok hi2_w, hngt,
                   below, haL_ok, hout1_ok, haR_ok, hout2_ok, hout3_ok, bind_ok]
        exact hout4_ok
      · rw [hout4_bytes, hout3_bytes, hout2_val, hout1_val, hbao_eq,
            List.map_append, List.map_append, haL_bytes, haR_bytes, hi1_nat, hi2_nat]
        simp only [List.append_assoc]

/-! ### 5. Bottom-up layer loop and end-to-end `outboard::finish_tree` C2SP + Bao proof -/

private theorem log2_div2 (n : Nat) (h : 2 ≤ n) : (n / 2).log2 + 1 = n.log2 := by
  have hpos : 0 < n / 2 := by omega
  have h1 : 2 ^ (n / 2).log2 ≤ n / 2 := Nat.log2_self_le (by omega)
  have h2 : n / 2 < 2 ^ ((n / 2).log2 + 1) := Nat.lt_log2_self
  have hlo : 2 ^ ((n / 2).log2 + 1) ≤ n := by rw [Nat.pow_succ]; omega
  have hhi : n < 2 ^ ((n / 2).log2 + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  have hlog : n.log2 = (n / 2).log2 + 1 := by
    rw [Nat.log2_eq_iff (by omega)]
    exact ⟨hlo, hhi⟩
  exact hlog.symm

private theorem finish_tree_loop_ind [rt : B3sumRuntime] (hb : Blake3Contract rt)
    (th : CoreTree) (baseLevel whole0 : Nat) (len : U64) (leaves : List (List UInt8))
    (hbase : baseLevel + whole0.log2 ≤ 53) :
    ∀ (rem : Nat) (cvs : S CoreCv) (layers : A outboard.Layer 64#usize) (depth : Usize)
      (hd1 : 1 ≤ depth.val) (hd64 : depth.val + rem ≤ 64),
      LayerPyramid th baseLevel whole0 len leaves cvs.val layers.val depth.val →
      let top := layers.val[depth.val - 1]'(by have h64 : layers.val.length = 64 := layers.property; omega)
      1 ≤ top.whole.val →
      top.whole.val.log2 = rem →
      top.at.val + 2 * top.whole.val - 1 ≤ cvs.val.length →
      (∀ r (hr : r < depth.val), (layers.val[r]'(by have h64 : layers.val.length = 64 := layers.property; omega)).at.val +
          (layers.val[r]'(by have h64 : layers.val.length = 64 := layers.property; omega)).whole.val ≤ top.at.val + top.whole.val) →
      ∃ (cvs' : S CoreCv) (layers' : A outboard.Layer 64#usize) (depth' : Usize),
        outboard.finish_tree_loop th cvs layers depth = ok (cvs', layers', depth') ∧
        ∃ (hd'_eq : depth'.val = depth.val + rem),
        cvs'.val.length = cvs.val.length ∧
        LayerPyramid th baseLevel whole0 len leaves cvs'.val layers'.val depth'.val ∧
        (layers'.val[depth'.val - 1]'(by have h64 : layers'.val.length = 64 := layers'.property; omega)).whole.val = 1 := by
  intro rem
  induction rem with
  | zero =>
    intro cvs layers depth hd1 hd64 hp top htw hlog hcap _
    have h64 : layers.val.length = 64 := layers.property
    have htw1 : top.whole.val = 1 := by
      have hlt : top.whole.val < 2 ^ (top.whole.val.log2 + 1) := Nat.lt_log2_self
      rw [hlog] at hlt; omega
    have htw_eq : top.whole = 1#usize := UScalar.eq_of_val_eq htw1
    obtain ⟨dm1, ⟨hdm1_ok, hdm1_w⟩, hdm1_v⟩ := sub_usize_both depth 1#usize (by change 1 ≤ depth.val; omega)
    have hdm1_nat : dm1.val = depth.val - 1 := by simpa using hdm1_v
    have hdm1_lift : Std.lift (Std.Usize.wrapping_sub depth 1#usize) = ok dm1 := congrArg ok hdm1_w
    have hget : Std.Array.index_usize layers dm1 = ok top := by
      simp only [Std.Array.index_usize, Std.Array.getElem?_Usize_eq, hdm1_nat,
                 List.getElem?_eq_getElem (by omega : depth.val - 1 < layers.val.length), top]
    refine ⟨cvs, layers, depth, ?_, by omega, rfl, hp, htw1⟩
    unfold outboard.finish_tree_loop
    rw [loop.eq_1]
    simp only [outboard.finish_tree_loop.body, And.intro hdm1_ok hdm1_lift, hget,
               htw_eq, ↓reduceIte, bind_ok]
  | succ rem' ih =>
    intro cvs layers depth hd1 hd64 hp top htw hlog hcap hmono
    have h64 : layers.val.length = 64 := layers.property
    have htw2 : 2 ≤ top.whole.val := by
      have hge := Nat.log2_self_le (n := top.whole.val) (by omega)
      rw [hlog] at hge
      have : 2 ≤ 2 ^ (rem' + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos rem'; omega
      omega
    have htw_ne1 : top.whole ≠ 1#usize := by
      intro h; have : top.whole.val = 1 := congrArg UScalar.val h; omega
    have hdm1_lt : depth.val - 1 < depth.val := by omega
    have hr_def : depth.val - 1 + 1 = depth.val := by omega
    have hmax := usize_max_ge
    obtain ⟨dm1, ⟨hdm1_ok, hdm1_w⟩, hdm1_v⟩ := sub_usize_both depth 1#usize (by change 1 ≤ depth.val; omega)
    have hdm1_nat : dm1.val = depth.val - 1 := by simpa using hdm1_v
    have hdm1_lift : Std.lift (Std.Usize.wrapping_sub depth 1#usize) = ok dm1 := congrArg ok hdm1_w
    have hget : Std.Array.index_usize layers dm1 = ok top := by
      simp only [Std.Array.index_usize, Std.Array.getElem?_Usize_eq, hdm1_nat,
                 List.getElem?_eq_getElem (by omega : depth.val - 1 < layers.val.length), top]
    -- `cvs[top.at..]`
    have hat_le : top.at.val ≤ cvs.val.length := by omega
    let s : S CoreCv := cvs.drop top.at
    let back_from : S CoreCv → S CoreCv := fun s2 =>
      Slice.from (cvs.val.setSlice! top.at.val s2.val) (by rw [List.length_setSlice!]; exact cvs.property)
    have hidx_from : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice CoreCv) cvs { start := top.at } =
        ok (s, back_from) := by
      simp only [core.slice.index.Slice.index_mut,
                 core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut,
                 Slice.length, hat_le, ↓reduceIte, s, back_from]
    -- `s.split_at_mut(top.whole)`
    have hs_len : s.val.length = cvs.val.length - top.at.val := by
      simp only [s, Slice.drop, Slice.from_val, List.length_drop]
    have hwh_le : top.whole.val ≤ s.val.length := by omega
    obtain ⟨⟨⟨ch_s, par_s⟩, back_split⟩, hsplit_ok, hch_eq, hpar_eq, hback_split⟩ :
        ∃ res, core.slice.Slice.split_at_mut s top.whole = ok res ∧
          res.1.1.val = s.val.take top.whole.val ∧
          res.1.2.val = s.val.drop top.whole.val ∧
          ∀ p' : S CoreCv, p'.val.length = (s.val.drop top.whole.val).length →
            (res.2 (res.1.1, p')).val = s.val.take top.whole.val ++ p'.val := by
      unfold core.slice.Slice.split_at_mut
      have h0 : top.whole ≤ s.length := hwh_le
      rw [dite_eq_left h0]
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · simp [List.splitAt_eq]
      · simp [List.splitAt_eq]
      · intro p' hp'
        simp only [List.splitAt_eq, Slice.length, Slice.from_val, hp', and_self, ↓reduceDIte]
    -- `pairs = top.whole / 2`
    have hdiv_nz : (2#usize).val ≠ 0 := by decide
    obtain ⟨pairs, hpairs_ok, hpairs_v⟩ := UScalar.div_spec (x := top.whole) (y := 2#usize) hdiv_nz
    have hpairs_nat : pairs.val = top.whole.val / 2 := by simpa using hpairs_v
    have h2p_le_w : 2 * pairs.val ≤ top.whole.val := by omega
    have h2p_max : 2 * pairs.val ≤ Usize.max :=
      le_trans h2p_le_w (by have := top.whole.hBounds; rw [Usize.max, Usize.numBits]; omega)
    obtain ⟨twoP, ⟨h2p_ok, h2p_w⟩, h2p_v⟩ := mul_usize_both 2#usize pairs (by change 2 * pairs.val ≤ Usize.max; exact h2p_max)
    have h2p_nat : twoP.val = 2 * pairs.val := by simpa using h2p_v
    have h2p_lift : Std.lift (Std.Usize.wrapping_mul 2#usize pairs) = ok twoP := congrArg ok h2p_w
    -- `s1 = ch_s[..2*pairs]`, `s2 = par_s[..pairs]`
    have h2p_le_ch : twoP.val ≤ ch_s.val.length := by rw [hch_eq, List.length_take]; omega
    let s1 : S CoreCv := Slice.from (ch_s.val.take twoP.val)
      (by rw [List.length_take]; exact le_trans (Nat.min_le_right ..) ch_s.property)
    have hs1_ok : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice CoreCv) ch_s { «end» := twoP } = ok s1 := by
      have hsl : List.slice 0 twoP.val ch_s.val = ch_s.val.take twoP.val := by simp [List.slice]
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
                 Slice.length, h2p_le_ch, ↓reduceIte, hsl, s1]
    have hp_le_par : pairs.val ≤ par_s.val.length := by rw [hpar_eq, List.length_drop, hs_len]; omega
    let s2 : S CoreCv := Slice.from (par_s.val.take pairs.val)
      (by rw [List.length_take]; exact le_trans (Nat.min_le_right ..) par_s.property)
    let back_to : S CoreCv → S CoreCv := fun s3 =>
      Slice.from (par_s.val.setSlice! 0 s3.val) (by rw [List.length_setSlice!]; exact par_s.property)
    have hs2_ok : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice CoreCv) par_s { «end» := pairs } = ok (s2, back_to) := by
      have hsl : List.slice 0 pairs.val par_s.val = par_s.val.take pairs.val := by simp [List.slice]
      simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
                 Slice.length, hp_le_par, ↓reduceIte, hsl, s2, back_to]
    -- Level `l = baseLevel + (depth - 1)`
    set r := depth.val - 1
    have hwhole_eq : top.whole.val = whole0 / 2 ^ r := hp.layer_whole r hdm1_lt
    have hr_log_le : r + rem' + 1 ≤ whole0.log2 := by
      have hpow_le : 2 ^ (rem' + 1) ≤ whole0 / 2 ^ r := by
        rw [← hwhole_eq, ← hlog]; exact Nat.log2_self_le (by omega)
      have hmul : 2 ^ (r + rem' + 1) ≤ whole0 := by
        have h1 : 2 ^ (r + rem' + 1) = 2 ^ (rem' + 1) * 2 ^ r := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [h1]
        have := Nat.div_mul_le_self whole0 (2 ^ r)
        exact le_trans (Nat.mul_le_mul_right _ hpow_le) this
      have hlt : whole0 < 2 ^ (whole0.log2 + 1) := Nat.lt_log2_self
      have hltp : 2 ^ (r + rem' + 1) < 2 ^ (whole0.log2 + 1) := lt_of_le_of_lt hmul hlt
      have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp hltp
      omega
    have hl_lt53 : baseLevel + r < 53 := by omega
    have hs1_len : s1.val.length = 2 * pairs.val := by rw [Slice.from_val, List.length_take]; omega
    have hs2_len : s2.val.length = pairs.val := by rw [Slice.from_val, List.length_take]; omega
    have hs1_get : ∀ j (hj : j < s1.val.length),
        s1.val[j]'hj = cvs.val[top.at.val + j]'(by omega) := by
      intro j hj
      simp only [s1, Slice.from_val, List.getElem_take, hch_eq, s, Slice.drop, List.getElem_drop]
    have htop_r : (layers.val[r]'(by omega)).whole.val = top.whole.val := rfl
    have hch_places : ∀ i (hi : i < s1.val.length),
        ValidPlace (baseLevel + r) i ∧ (s1.val[i]'hi).place.val = placeNat (baseLevel + r) i := by
      intro i hi
      rw [hs1_get i hi]
      have hcv := hp.layer_cvs r hdm1_lt i (by omega)
      exact ⟨hcv.1, hcv.2.1⟩
    obtain ⟨s3, hs3_ok, hs3_len, hs3_spec⟩ :=
      hb.parent_cvs_exact th s1 s2 (baseLevel + r) hl_lt53 (by omega) hch_places
    -- `rem_mod = top.whole % 2`
    obtain ⟨rem2, hrem2_ok, hrem2_v'⟩ := Checked.succeeds (UScalar.rem_spec (x := top.whole) (y := 2#usize) hdiv_nz)
    have hrem2_v : rem2.val = top.whole.val % 2 := by simpa using hrem2_v'
    -- Compute `last'` (odd vs even branch)
    have hlast_branch : ∃ last' : CoreLastCv,
        (if rem2 = 1#usize then do
          let i3 ← top.whole - 1#usize
          let c ← Slice.index_usize ch_s i3
          let last1 ← blake3_servil_core.throughput.TreeHasher.last_parent_cv th c top.last
          ok (back_to s3, last1)
        else ok (back_to s3, top.last)) = ok (back_to s3, last') ∧
        (if rem2 = 1#usize then do
          let i3 ← Std.lift (Std.Usize.wrapping_sub top.whole 1#usize)
          let c ← Slice.index_usize ch_s i3
          let last1 ← blake3_servil_core.throughput.TreeHasher.last_parent_cv th c top.last
          ok (back_to s3, last1)
        else ok (back_to s3, top.last)) = ok (back_to s3, last') ∧
        last'.first_chunk.val = pairs.val * 2 ^ (baseLevel + (r + 1)) ∧
        1024 * pairs.val * 2 ^ (baseLevel + (r + 1)) + last'.len.val = len.val ∧
        last'.value.val.map byte =
          merkleCv (thKey th) (thFlags th) (leaves.drop (pairs.val * 2 ^ (r + 1))) := by
      by_cases hodd : top.whole.val % 2 = 1
      · have hr1 : rem2 = 1#usize := UScalar.eq_of_val_eq (by rw [hrem2_v, hodd]; rfl)
        obtain ⟨wm1, ⟨hwm1_ok, hwm1_w⟩, hwm1_v⟩ := sub_usize_both top.whole 1#usize (by change 1 ≤ top.whole.val; omega)
        have hwm1_nat : wm1.val = 2 * pairs.val := by
          change wm1.val = top.whole.val - 1 at hwm1_v; omega
        have hwm1_lt_ch : wm1.val < ch_s.val.length := by rw [hch_eq, List.length_take]; omega
        have hch_last : ch_s.val[wm1.val]'hwm1_lt_ch = cvs.val[top.at.val + 2 * pairs.val]'(by omega) := by
          simp only [hch_eq, List.getElem_take, s, Slice.drop, Slice.from_val, List.getElem_drop, hwm1_nat]
        have hget_c : Slice.index_usize ch_s wm1 = ok (cvs.val[top.at.val + 2 * pairs.val]'(by omega)) := by
          simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hwm1_lt_ch, hch_last]
        have hcv_odd := hp.layer_cvs r hdm1_lt (2 * pairs.val) (by omega)
        have hfc_top := hp.layer_last_fc r hdm1_lt
        have hlen_top := hp.layer_last_len r hdm1_lt
        change 1024 * top.whole.val * 2 ^ (baseLevel + r) + top.last.len.val = len.val at hlen_top
        have hfc_eq : top.last.first_chunk.val = (2 * pairs.val + 1) * 2 ^ (baseLevel + r) := by
          rw [hfc_top]; congr 1; omega
        have hroom_u64 : 1024 * 2 ^ (baseLevel + r) + top.last.len.val < 2 ^ 64 := by
          have hlb := len.hBounds; rw [UScalarTy.U64_numBits_eq] at hlb
          have hmul : 1024 * 2 ^ (baseLevel + r) ≤ 1024 * top.whole.val * 2 ^ (baseLevel + r) := by
            have : 1 ≤ top.whole.val := by omega
            have h1 : 1024 * 1 ≤ 1024 * top.whole.val := Nat.mul_le_mul_left _ this
            simpa [Nat.mul_one] using Nat.mul_le_mul_right (2 ^ (baseLevel + r)) h1
          omega
        obtain ⟨last1, hl1_ok, hl1_fc, hl1_len, hl1_bytes⟩ :=
          hb.last_parent_cv_exact th (cvs.val[top.at.val + 2 * pairs.val]'(by omega))
            top.last (baseLevel + r) pairs.val hcv_odd.1 hcv_odd.2.1 hfc_eq hroom_u64
        have hwm1_lift : Std.lift (Std.Usize.wrapping_sub top.whole 1#usize) = ok wm1 := congrArg ok hwm1_w
        refine ⟨last1, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [hr1, ↓reduceIte, hwm1_ok, hget_c,
                     blake3_servil_core.throughput.TreeHasher.last_parent_cv, hl1_ok, bind_ok]
        · simp only [hr1, ↓reduceIte, hwm1_lift, hget_c,
                     blake3_servil_core.throughput.TreeHasher.last_parent_cv, hl1_ok, bind_ok]
        · rw [hl1_fc, show baseLevel + (r + 1) = (baseLevel + r) + 1 by omega, mul_pow_succ]
        · rw [hl1_len, ← hlen_top, show baseLevel + (r + 1) = (baseLevel + r) + 1 by omega,
              Nat.mul_assoc, Nat.mul_assoc, mul_pow_succ]
          have htw_odd : top.whole.val = 2 * pairs.val + 1 := by omega
          rw [htw_odd, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc]; omega
        · rw [hl1_bytes, hcv_odd.2.2, hp.layer_last_cv r hdm1_lt]
          have hdrop_len_lo : 2 ^ r < (leaves.drop (pairs.val * 2 ^ (r + 1))).length := by
            rw [List.length_drop, hp.leaves_len]
            have hdm := Nat.div_add_mod whole0 (2 ^ r)
            have h1 : (2 * pairs.val + 1) * 2 ^ r ≤ whole0 := by
              rw [show 2 * pairs.val + 1 = whole0 / 2 ^ r by omega, Nat.mul_comm]; omega
            have h2 : pairs.val * 2 ^ (r + 1) + 2 ^ r = (2 * pairs.val + 1) * 2 ^ r :=
              (add1_mul_pow pairs.val r).symm
            omega
          have hdrop_len_hi : (leaves.drop (pairs.val * 2 ^ (r + 1))).length ≤ 2 ^ (r + 1) := by
            rw [List.length_drop, hp.leaves_len]
            have hlt_mod : whole0 % 2 ^ r < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
            have hdm := Nat.div_add_mod whole0 (2 ^ r)
            have h1 : whole0 < (2 * pairs.val + 2) * 2 ^ r := by
              rw [show 2 * pairs.val + 2 = whole0 / 2 ^ r + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
              omega
            have h2 : (2 * pairs.val + 2) * 2 ^ r = pairs.val * 2 ^ (r + 1) + 2 ^ (r + 1) := by
              rw [mul_pow_succ, show 2 ^ (r + 1) = 2 * 2 ^ r by rw [Nat.pow_succ, Nat.mul_comm], ← Nat.add_mul]
            omega
          rw [merkleCv_split (thKey th) (thFlags th) hdrop_len_lo hdrop_len_hi]
          congr 1
          · congr 1; unfold nodeLeaves; rw [mul_pow_succ]
          · congr 1; rw [List.drop_drop, ← add1_mul_pow]
            congr 1; change top.whole.val * 2 ^ r = (2 * pairs.val + 1) * 2 ^ r
            congr 1; omega
      · have hr_ne : rem2 ≠ 1#usize := by
          intro h; have : rem2.val = 1 := congrArg UScalar.val h; omega
        have heven : top.whole.val = 2 * pairs.val := by omega
        refine ⟨top.last, by simp [hr_ne], by simp [hr_ne], ?_, ?_, ?_⟩
        · have hfc_r := hp.layer_last_fc r hdm1_lt
          change top.last.first_chunk.val = top.whole.val * 2 ^ (baseLevel + r) at hfc_r
          rw [hfc_r, heven, show baseLevel + (r + 1) = (baseLevel + r) + 1 by omega, mul_pow_succ]
        · have hlen_r := hp.layer_last_len r hdm1_lt
          change 1024 * top.whole.val * 2 ^ (baseLevel + r) + top.last.len.val = len.val at hlen_r
          rw [← hlen_r, heven, show baseLevel + (r + 1) = (baseLevel + r) + 1 by omega,
              Nat.mul_assoc, Nat.mul_assoc, mul_pow_succ]
        · have hcv_r := hp.layer_last_cv r hdm1_lt
          change top.last.value.val.map byte = merkleCv (thKey th) (thFlags th) (leaves.drop (top.whole.val * 2 ^ r)) at hcv_r
          rw [hcv_r, heven, mul_pow_succ]
    obtain ⟨last', hlast_dev, hlast_rel, hl'_fc, hl'_len, hl'_bytes⟩ := hlast_branch
    -- `at' = top.at + top.whole`, `depth1 = depth + 1`
    have hat_w_max : top.at.val + top.whole.val ≤ Usize.max :=
      le_trans (by omega : top.at.val + top.whole.val ≤ cvs.val.length) cvs.property
    obtain ⟨at', ⟨hat'_ok, hat'_w⟩, hat'_v⟩ := add_usize_both top.at top.whole hat_w_max
    have hat'_lift : Std.lift (Std.Usize.wrapping_add top.at top.whole) = ok at' := congrArg ok hat'_w
    have h64_le_max : 64 ≤ Usize.max := by
      rw [UScalar.max] at hmax; rw [Usize.max, Usize.numBits]; omega
    obtain ⟨depth1, ⟨hd1_ok, hd1_w⟩, hd1_v⟩ :=
      add_usize_both depth 1#usize (by change depth.val + 1 ≤ Usize.max; omega)
    have hd1_nat : depth1.val = depth.val + 1 := by simpa using hd1_v
    have hd1_lift : Std.lift (Std.Usize.wrapping_add depth 1#usize) = ok depth1 := congrArg ok hd1_w
    let newLayer : outboard.Layer := { «at» := at', whole := pairs, last := last' }
    let layers1 : A outboard.Layer 64#usize :=
      Std.Array.from (layers.val.set depth.val newLayer) (by rw [List.length_set]; exact layers.property)
    have hl1_64 : layers1.val.length = 64 := layers1.property
    have hupd_layers : Std.Array.update layers depth newLayer = ok layers1 := by
      simp only [Std.Array.update, Std.Array.getElem?_Usize_eq,
                 List.getElem?_eq_getElem (by omega : depth.val < layers.val.length), layers1]
    let parents1 := back_to s3
    let s4 := back_split (ch_s, parents1)
    let cvs1 := back_from s4
    have hpar1_len : parents1.val.length = (s.val.drop top.whole.val).length := by
      simp only [parents1, back_to, Slice.from_val, List.length_setSlice!, hpar_eq]
    have hs4_val : s4.val = s.val.take top.whole.val ++ parents1.val := hback_split parents1 hpar1_len
    have hs4_len : s4.val.length = cvs.val.length - top.at.val := by
      rw [hs4_val, List.length_append, List.length_take, hpar1_len, List.length_drop, hs_len]; omega
    have hcvs1_len : cvs1.val.length = cvs.val.length := by
      simp only [cvs1, back_from, Slice.from_val, List.length_setSlice!]
    have hcvs1_pref : ∀ k (hk : k < top.at.val + top.whole.val),
        cvs1.val[k]'(by omega) = cvs.val[k]'(by omega) := by
      intro k hk
      simp only [cvs1, back_from, Slice.from_val]
      by_cases hka : k < top.at.val
      · exact List.getElem_setSlice!_prefix cvs.val s4.val top.at.val k ⟨hka, by omega⟩
      · rw [List.getElem_setSlice!_middle cvs.val s4.val top.at.val k ⟨by omega, by omega, by omega⟩]
        simp only [hs4_val]
        rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
        simp only [s, Slice.drop, Slice.from_val, List.getElem_drop]
        congr 1; omega
    have hcvs1_new : ∀ j (hj : j < pairs.val),
        cvs1.val[at'.val + j]'(by omega) = s3.val[j]'(by omega) := by
      intro j hj
      simp only [cvs1, back_from, Slice.from_val]
      rw [List.getElem_setSlice!_middle cvs.val s4.val top.at.val (at'.val + j) ⟨by omega, by omega, by omega⟩]
      simp only [hs4_val]
      rw [List.getElem_append_right (by rw [List.length_take]; omega)]
      have hsub : at'.val + j - top.at.val - (s.val.take top.whole.val).length = j := by
        rw [List.length_take]; omega
      simp only [hsub, parents1, back_to, Slice.from_val]
      rw [List.getElem_setSlice!_middle par_s.val s3.val 0 j ⟨Nat.zero_le _, by omega, by omega⟩]
      simp
    -- Prove `LayerPyramid` holds for `(cvs1, layers1, depth + 1)`!
    have hp1 : LayerPyramid th baseLevel whole0 len leaves cvs1.val layers1.val depth1.val := by
      refine ⟨by omega, hp.leaves_len, hp.leaves_32, hp.whole_pos,
              ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk
        by_cases hkd : k < depth.val
        · simp only [layers1, Std.Array.from_val, List.getElem_set_ne (by omega : depth.val ≠ k)]
          exact hp.layer_whole k hkd
        · have hke : k = depth.val := by omega
          subst hke
          simp only [layers1, Std.Array.from_val, List.getElem_set_self, newLayer, hpairs_nat, hwhole_eq]
          rw [Nat.div_div_eq_div_mul, show 2 ^ r * 2 = 2 ^ depth.val by
                rw [show depth.val = r + 1 by omega, Nat.pow_succ]]
      · intro k hk
        by_cases hkd : k < depth.val
        · simp only [layers1, Std.Array.from_val, List.getElem_set_ne (by omega : depth.val ≠ k), hcvs1_len]
          exact hp.layer_bounds k hkd
        · have hke : k = depth.val := by omega
          subst hke
          simp only [layers1, Std.Array.from_val, List.getElem_set_self, newLayer, hcvs1_len]; omega
      · intro k hk j hj
        by_cases hkd : k < depth.val
        · have hlk : layers1.val[k]'(by omega) = layers.val[k]'(by omega) := by
            simp only [layers1, Std.Array.from_val, List.getElem_set_ne (by omega : depth.val ≠ k)]
          have hbd := hmono k hkd
          have hcv := hp.layer_cvs k hkd j (by simpa [hlk] using hj)
          have hpre := hcvs1_pref ((layers.val[k]'(by omega)).at.val + j) (by rw [hlk] at hj; omega)
          simpa only [hlk, hpre] using hcv
        · have hke : k = depth.val := by omega
          subst hke
          have hj_p : j < pairs.val := by
            simpa [layers1, Std.Array.from_val, List.getElem_set_self, newLayer] using hj
          have hidx_new : cvs1.val[(layers1.val[depth.val]'(by omega)).at.val + j]'(by
                simp only [layers1, Std.Array.from_val, List.getElem_set_self, newLayer, hcvs1_len]; omega) =
              s3.val[j]'(by omega) := by
            simpa only [layers1, Std.Array.from_val, List.getElem_set_self, newLayer] using hcvs1_new j hj_p
          have hsp := hs3_spec j (by omega)
          have hvp : ValidPlace (baseLevel + depth.val) j := by
            have h0 := (hp.layer_cvs r hdm1_lt (2 * j) (by omega)).1
            rcases h0 with ⟨_, hk0⟩
            refine ⟨by omega, ?_⟩
            have hpow : 2 ^ (53 - (baseLevel + r)) = 2 * 2 ^ (53 - (baseLevel + depth.val)) := by
              rw [show 53 - (baseLevel + r) = (53 - (baseLevel + depth.val)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
            omega
          refine ⟨hvp, ?_, ?_⟩
          · rw [hidx_new, hsp.1, show baseLevel + depth.val = baseLevel + r + 1 by omega]
          · rw [hidx_new, hsp.2, hs1_get (2 * j) (by omega), hs1_get (2 * j + 1) (by omega)]
            have hL := (hp.layer_cvs r hdm1_lt (2 * j) (by omega)).2.2
            have hR := (hp.layer_cvs r hdm1_lt (2 * j + 1) (by omega)).2.2
            rw [hL, hR]
            have hnl_len : (nodeLeaves leaves depth.val j).length = 2 ^ (r + 1) := by
              unfold nodeLeaves
              rw [List.length_take, List.length_drop, hp.leaves_len, show depth.val = r + 1 by omega]
              have hdm := Nat.div_add_mod whole0 (2 ^ r)
              have hle_w : (2 * j + 2) * 2 ^ r ≤ whole0 := by
                have h2j2 : 2 * j + 2 ≤ whole0 / 2 ^ r := by omega
                have := Nat.mul_le_mul_right (2 ^ r) h2j2
                rw [Nat.mul_comm (whole0 / 2 ^ r) (2 ^ r)] at this; omega
              have hmul : j * 2 ^ (r + 1) + 2 ^ (r + 1) = (2 * j + 2) * 2 ^ r := by
                rw [mul_pow_succ, show 2 ^ (r + 1) = 2 * 2 ^ r by rw [Nat.pow_succ, Nat.mul_comm], ← Nat.add_mul]
              omega
            have hlo_r : 2 ^ r < (nodeLeaves leaves depth.val j).length := by
              rw [hnl_len, Nat.pow_succ]; have := Nat.two_pow_pos r; omega
            rw [merkleCv_split (thKey th) (thFlags th) hlo_r (by omega)]
            rw [show depth.val = r + 1 by omega, nodeLeaves_take_half, nodeLeaves_drop_half]
      · intro k hk
        by_cases hkd : k < depth.val
        · simp only [layers1, Std.Array.from_val, List.getElem_set_ne (by omega : depth.val ≠ k)]
          exact hp.layer_last_fc k hkd
        · have hke : k = depth.val := by omega
          subst hke
          simp only [layers1, Std.Array.from_val, List.getElem_set_self, newLayer,
                     show baseLevel + depth.val = baseLevel + (r + 1) by omega]
          exact hl'_fc
      · intro k hk
        by_cases hkd : k < depth.val
        · simp only [layers1, Std.Array.from_val, List.getElem_set_ne (by omega : depth.val ≠ k)]
          exact hp.layer_last_len k hkd
        · have hke : k = depth.val := by omega
          subst hke
          simp only [layers1, Std.Array.from_val, List.getElem_set_self, newLayer,
                     show baseLevel + depth.val = baseLevel + (r + 1) by omega]
          exact hl'_len
      · intro k hk
        by_cases hkd : k < depth.val
        · simp only [layers1, Std.Array.from_val, List.getElem_set_ne (by omega : depth.val ≠ k)]
          exact hp.layer_last_cv k hkd
        · have hke : k = depth.val := by omega
          subst hke
          simp only [layers1, Std.Array.from_val, List.getElem_set_self, newLayer,
                     show depth.val = r + 1 by omega]
          exact hl'_bytes
    have htop1 : layers1.val[depth1.val - 1]'(by omega) = newLayer := by
      simp only [layers1, Std.Array.from_val, show depth1.val - 1 = depth.val by omega, List.getElem_set_self]
    have hlog1 : pairs.val.log2 = rem' := by
      have := log2_div2 top.whole.val htw2
      rw [← hpairs_nat, hlog] at this; omega
    have hmono1 : ∀ k (hk : k < depth1.val),
        (layers1.val[k]'(by omega)).at.val +
          (layers1.val[k]'(by omega)).whole.val ≤ at'.val + pairs.val := by
      intro k hk
      by_cases hkd : k < depth.val
      · simp only [layers1, Std.Array.from_val, List.getElem_set_ne (by omega : depth.val ≠ k)]
        have := hmono k hkd; omega
      · have hke : k = depth.val := by omega
        subst hke
        simp only [layers1, Std.Array.from_val, List.getElem_set_self, newLayer]; omega
    obtain ⟨cvs', layers', depth', hloop', hd'_eq, hlen', hp', htop'⟩ :=
      ih cvs1 layers1 depth1 (by omega) (by omega) hp1
        (by rw [htop1]; change 1 ≤ pairs.val; omega)
        (by rw [htop1]; exact hlog1)
        (by rw [htop1, hcvs1_len]; change at'.val + 2 * pairs.val - 1 ≤ cvs.val.length; omega)
        (by rw [htop1]; exact hmono1)
    have hbody : outboard.finish_tree_loop.body th cvs layers depth = ok (.cont (cvs1, layers1, depth1)) := by
      simp only [outboard.finish_tree_loop.body, And.intro hdm1_ok hdm1_lift, hget,
                 htw_ne1, ↓reduceIte, hidx_from, hsplit_ok, hpairs_ok,
                 And.intro h2p_ok h2p_lift, hs1_ok, hs2_ok,
                 blake3_servil_core.throughput.TreeHasher.parent_cvs, hs3_ok, hrem2_ok,
                 And.intro hlast_dev hlast_rel, And.intro hat'_ok hat'_lift,
                 hupd_layers, And.intro hd1_ok hd1_lift, bind_ok, uncurry_apply_pair,
                 parents1, s4, cvs1, newLayer]
    refine ⟨cvs', layers', depth', ?_, by omega, by rw [hlen', hcvs1_len], hp', htop'⟩
    unfold outboard.finish_tree_loop
    rw [loop.eq_1]
    simp only [hbody, bind_ok]
    exact hloop'

/-- **Theorem (`B3sumVerify.outboard_finish_tree_exact`):** For EVERY `whole_groups ≥ 1`
    (arbitrary file size `len > 16 KiB`), given valid 16 KiB whole-group leaf CVs in
    `cvs[..whole_groups]` at subtree level `baseLevel` (`baseLevel + whole_groups.log2 ≤ 53`)
    and right-edge final group `last`, with `2 * whole_groups ≤ cvs.length` and room for
    `64 * whole_groups` bytes in `out`, unmodified `b3sum::outboard::finish_tree` succeeds
    in BOTH `dev` and `release`, appends the **exact recursive Bao-tree pre-order outboard**
    `baoPreOrder (thKey th) (thFlags th) leaves` (exact length `64 * whole_groups` bytes!),
    AND returns the **exact C2SP `Blake3.output` root digest** `merkleRoot (thKey th) (thFlags th) leaves`! -/
theorem outboard_finish_tree_exact [rt : B3sumRuntime] (hb : Blake3Contract rt)
    (th : CoreTree) (baseLevel : Nat) (len : U64) (whole_groups : Usize)
    (last : CoreLastCv) (cvs : S CoreCv) (out : alloc.vec.Vec U8)
    (hpos : 1 ≤ whole_groups.val)
    (hlevel : baseLevel + whole_groups.val.log2 ≤ 53)
    (hcap : 2 * whole_groups.val ≤ cvs.val.length)
    (hroom : out.val.length + 64 * whole_groups.val ≤ Usize.max)
    (hleaves : ∀ j (hj : j < whole_groups.val),
      ValidPlace baseLevel j ∧ (cvs.val[j]'(by omega)).place.val = placeNat baseLevel j)
    (hlast_fc : last.first_chunk.val = whole_groups.val * 2 ^ baseLevel)
    (hlast_len : 1024 * whole_groups.val * 2 ^ baseLevel + last.len.val = len.val) :
    let leaves : List (List UInt8) :=
      ((cvs.val.take whole_groups.val).map fun c => c.value.val.map byte) ++
        [last.value.val.map byte]
    ∃ (h : blake3_servil_core.Hash) (cvs' : S CoreCv) (out' : alloc.vec.Vec U8),
      outboard.finish_tree th len whole_groups last cvs out = ok (h, cvs', out') ∧
      out'.val.map byte = out.val.map byte ++ baoPreOrder (thKey th) (thFlags th) leaves ∧
      out'.val.length = out.val.length + 64 * whole_groups.val ∧
      h.val.map byte = merkleRoot (thKey th) (thFlags th) leaves := by
  intro leaves
  have hleaves_len : leaves.length = whole_groups.val + 1 := by
    simp only [leaves, List.length_append, List.length_map, List.length_take, List.length_singleton]
    omega
  have hleaves_32 : ∀ x ∈ leaves, x.length = 32 := by
    intro x hx
    simp only [leaves, List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨c, _, rfl⟩ | rfl
    · simp [c.value.property]
    · simp [last.value.property]
  let initLayer : outboard.Layer := { «at» := 0#usize, whole := whole_groups, last := last }
  let initLayers : A outboard.Layer 64#usize := Std.Array.repeat 64#usize initLayer
  have hinit_get : ∀ i (hi : i < initLayers.val.length), initLayers.val[i]'hi = initLayer := by
    intro i hi
    change (List.replicate 64 initLayer)[i]'hi = initLayer
    exact List.getElem_replicate _
  have hp0 : LayerPyramid th baseLevel whole_groups.val len leaves cvs.val initLayers.val 1 := by
    refine ⟨by rw [initLayers.property]; decide, hleaves_len, hleaves_32, hpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr; have hr0 : r = 0 := by omega
      subst hr0; rw [hinit_get 0 _]; simp [initLayer]
    · intro r hr; rw [hinit_get r _]; change (0#usize).val + whole_groups.val ≤ cvs.val.length
      rw [show (0#usize).val = 0 from rfl]; omega
    · intro r hr j hj; have hr0 : r = 0 := by omega
      subst hr0
      have hj' : j < whole_groups.val := by rw [hinit_get 0 _] at hj; exact hj
      have h0 := hleaves j hj'
      have hat0 : (initLayers.val[0]'(by rw [initLayers.property]; decide)).at.val = 0 := by
        rw [hinit_get 0 _]; rfl
      refine ⟨h0.1, by simp only [hat0, Nat.zero_add, Nat.add_zero]; exact h0.2, ?_⟩
      simp only [hat0, Nat.zero_add]
      rw [nodeLeaves_zero_singleton leaves j (by omega), merkleCv_singleton]
      simp only [leaves]
      rw [List.getElem_append_left (by simp [List.length_take]; omega),
          List.getElem_map, List.getElem_take]
    · intro r hr; have hr0 : r = 0 := by omega
      subst hr0; rw [hinit_get 0 _]; simpa [initLayer] using hlast_fc
    · intro r hr; have hr0 : r = 0 := by omega
      subst hr0; rw [hinit_get 0 _]; simpa [initLayer] using hlast_len
    · intro r hr; have hr0 : r = 0 := by omega
      subst hr0; rw [hinit_get 0 _]
      change last.value.val.map byte = merkleCv (thKey th) (thFlags th) (leaves.drop (whole_groups.val * 1))
      rw [Nat.mul_one]
      have hdrop : leaves.drop whole_groups.val = [last.value.val.map byte] := by
        simp only [leaves]
        have hlen_p : ((cvs.val.take whole_groups.val).map fun c => c.value.val.map byte).length = whole_groups.val := by
          simp [List.length_take]; omega
        rw [List.drop_append, hlen_p, List.drop_of_length_le (by omega), Nat.sub_self, List.drop_zero, List.nil_append]
      rw [hdrop, merkleCv_singleton]
  have hlog_le : 1 + whole_groups.val.log2 ≤ 64 := by omega
  obtain ⟨cvs1, layers1, depth, hloop, hd_eq, hcvs1_len, hp1, htop_w1⟩ :=
    finish_tree_loop_ind hb th baseLevel whole_groups.val len leaves hlevel
      whole_groups.val.log2 cvs initLayers 1#usize (by decide) hlog_le hp0
      (by rw [hinit_get _ _]; exact hpos)
      (by rw [hinit_get _ _])
      (by rw [hinit_get _ _]; change (0#usize).val + 2 * whole_groups.val - 1 ≤ cvs.val.length; rw [show (0#usize).val = 0 from rfl]; omega)
      (by intro r _; rw [hinit_get r _, hinit_get _ _])
  have hd_val : depth.val = whole_groups.val.log2 + 1 := by change depth.val = 1 + _ at hd_eq; omega
  obtain ⟨dm1, ⟨hdm1_ok, hdm1_w⟩, hdm1_v⟩ := sub_usize_both depth 1#usize (by change 1 ≤ depth.val; omega)
  have hdm1_nat : dm1.val = depth.val - 1 := by simpa using hdm1_v
  have hdm1_lift : Std.lift (Std.Usize.wrapping_sub depth 1#usize) = ok dm1 := congrArg ok hdm1_w
  have hl1_64 : layers1.val.length = 64 := layers1.property
  have hdm1_lt64 : depth.val - 1 < layers1.val.length := by omega
  set top := layers1.val[depth.val - 1]'hdm1_lt64
  have hget_top : Std.Array.index_usize layers1 dm1 = ok top := by
    simp only [Std.Array.index_usize, Std.Array.getElem?_Usize_eq, hdm1_nat,
               List.getElem?_eq_getElem hdm1_lt64, top]
  -- Slice `layers1[..depth]`
  have hmax_ge : 64 ≤ Usize.max := by
    have h1 := usize_max_ge
    rw [UScalar.max] at h1
    rw [Usize.max, Usize.numBits]
    omega
  let layerSlice : S outboard.Layer := Slice.from (layers1.val.take depth.val)
    (by rw [List.length_take, hl1_64]; omega)
  have hslice_ok : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice outboard.Layer)) layers1 { «end» := depth } =
      ok layerSlice := by
    have hd_le64 : depth.val ≤ layers1.val.length := by omega
    have hsl : List.slice 0 depth.val layers1.val = layers1.val.take depth.val := by simp [List.slice]
    simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
               core.slice.index.SliceIndexRangeToUsizeSlice.index,
               Std.Array.to_slice, Slice.length, Slice.from_val, hd_le64, ↓reduceIte, hsl, layerSlice]
  have hp_slice : LayerPyramid th baseLevel whole_groups.val len leaves cvs1.val layerSlice.val depth.val := by
    refine ⟨by rw [Slice.from_val, List.length_take, hl1_64]; omega,
            hp1.leaves_len, hp1.leaves_32, hp1.whole_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr; simpa only [layerSlice, Slice.from_val, List.getElem_take] using hp1.layer_whole r hr
    · intro r hr; simpa only [layerSlice, Slice.from_val, List.getElem_take] using hp1.layer_bounds r hr
    · intro r hr j hj; simpa only [layerSlice, Slice.from_val, List.getElem_take] using hp1.layer_cvs r hr j (by simpa only [layerSlice, Slice.from_val, List.getElem_take] using hj)
    · intro r hr; simpa only [layerSlice, Slice.from_val, List.getElem_take] using hp1.layer_last_fc r hr
    · intro r hr; simpa only [layerSlice, Slice.from_val, List.getElem_take] using hp1.layer_last_len r hr
    · intro r hr; simpa only [layerSlice, Slice.from_val, List.getElem_take] using hp1.layer_last_cv r hr
  have hnl_root : nodeLeaves leaves depth.val 0 = leaves := by
    unfold nodeLeaves
    simp only [Nat.zero_mul, List.drop_zero]
    apply List.take_of_length_le
    rw [hleaves_len, hd_val]
    have := Nat.lt_log2_self (n := whole_groups.val)
    omega
  have hbao_len : (baoPreOrder (thKey th) (thFlags th) leaves).length = 64 * whole_groups.val := by
    have := bao_preorder_length (thKey th) (thFlags th) leaves (by omega) hleaves_32
    rw [hleaves_len] at this; simpa using this
  have h2w_max : 2 * whole_groups.val ≤ Usize.max := le_trans hcap cvs.property
  obtain ⟨out1, hout1_ok, hout1_bytes⟩ :=
    outboard_node_eq_bao_preorder hb hp_slice h2w_max depth.val depth 0#usize out
      rfl (le_refl _) (by simp [hleaves_len]) (by rw [show (0#usize).val = 0 from rfl, hnl_root, hbao_len]; exact hroom)
  rw [show (0#usize).val = 0 from rfl, hnl_root] at hout1_bytes
  have htop_at_lt : top.at.val < cvs1.val.length := by
    have := hp1.layer_bounds (depth.val - 1) (by omega)
    dsimp only [top] at *; omega
  have hget_c : Slice.index_usize cvs1 top.at = ok (cvs1.val[top.at.val]'htop_at_lt) := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem htop_at_lt]
  have htop_cv := hp1.layer_cvs (depth.val - 1) (by omega) 0 (by rw [htop_w1]; omega)
  have htop_fc := hp1.layer_last_fc (depth.val - 1) (by omega)
  have htop_len := hp1.layer_last_len (depth.val - 1) (by omega)
  have htop_last := hp1.layer_last_cv (depth.val - 1) (by omega)
  rw [htop_w1, Nat.one_mul] at htop_fc htop_last
  rw [htop_w1, Nat.mul_one] at htop_len
  obtain ⟨h, hh_ok, hh_bytes⟩ :=
    hb.root_hash_exact th (cvs1.val[top.at.val]'htop_at_lt) top.last
      (baseLevel + (depth.val - 1)) len htop_cv.1 (by simpa using htop_cv.2.1) htop_fc htop_len
  have hlc_root : Blake3.leftCount leaves.length = 2 ^ (depth.val - 1) := by
    apply leftCount_eq_pow2
    · rw [hleaves_len, show depth.val - 1 = whole_groups.val.log2 by omega]
      have := Nat.log2_self_le (n := whole_groups.val) (by omega); omega
    · rw [hleaves_len, show depth.val - 1 + 1 = whole_groups.val.log2 + 1 by omega]
      have := Nat.lt_log2_self (n := whole_groups.val); omega
  have hh_root : h.val.map byte = merkleRoot (thKey th) (thFlags th) leaves := by
    unfold merkleRoot
    rw [hh_bytes, hlc_root, htop_last]
    have hL_eq : (cvs1.val[top.at.val]'htop_at_lt).value.val.map byte =
        merkleCv (thKey th) (thFlags th) (leaves.take (2 ^ (depth.val - 1))) := by
      have := htop_cv.2.2
      simp only [Nat.add_zero, nodeLeaves, Nat.zero_mul, List.drop_zero] at this
      exact this
    rw [hL_eq]
  have hout1_len : out1.val.length = out.val.length + 64 * whole_groups.val := by
    have hm := congrArg List.length hout1_bytes
    simp only [List.length_map, List.length_append, hbao_len] at hm
    exact hm
  refine ⟨h, cvs1, out1, ?_, hout1_bytes, hout1_len, hh_root⟩
  simp only [outboard.finish_tree, hloop, uncurry_apply_pair,
             And.intro hdm1_ok hdm1_lift, hget_top, hslice_ok, hout1_ok, hget_c,
             blake3_servil_core.throughput.TreeHasher.root_hash, hh_ok, bind_ok, initLayer, initLayers]

/-- **Theorem (`B3sumVerify.outboard_finish_tree_single_pair`):** Concrete 2-group
    specialization (`whole_groups = 1`): `outboard::finish_tree` emits the single
    64-byte root parent record `cvs[0].value ++ last.value` and returns the exact
    C2SP root digest of `(cvs[0], last)`. -/
theorem outboard_finish_tree_single_pair [rt : B3sumRuntime] (hb : Blake3Contract rt)
    (th : CoreTree) (len : U64) (last : CoreLastCv) (cvs : S CoreCv) (out : alloc.vec.Vec U8)
    (hcap : 2 ≤ cvs.val.length) (hroom : out.val.length + 64 ≤ Usize.max)
    (hc0 : (cvs.val[0]'(by omega)).place.val = placeNat 4 0)
    (hlast_fc : last.first_chunk.val = 16)
    (hlast_len : 16384 + last.len.val = len.val) :
    ∃ (h : blake3_servil_core.Hash) (cvs' : S CoreCv) (out' : alloc.vec.Vec U8),
      outboard.finish_tree th len 1#usize last cvs out = ok (h, cvs', out') ∧
      out'.val.map byte =
        out.val.map byte ++ (cvs.val[0]'(by omega)).value.val.map byte ++ last.value.val.map byte ∧
      h.val.map byte =
        c2spRootBytesBytes (thKey th) (thFlags th)
          ((cvs.val[0]'(by omega)).value.val.map byte) (last.value.val.map byte) := by
  have h1 : (1#usize).val = 1 := rfl
  obtain ⟨h, cvs', out', hok, hbytes, _, hroot⟩ :=
    outboard_finish_tree_exact hb th 4 len 1#usize last cvs out
      (by decide) (by decide) (by simpa [h1] using hcap) (by simpa [h1] using hroom)
      (by intro j hj; have hj0 : j = 0 := by rw [h1] at hj; omega
          subst hj0; exact ⟨⟨by decide, by decide⟩, hc0⟩)
      (by simpa [h1] using hlast_fc) (by simpa [h1] using hlast_len)
  have hleaves_eq :
      ((cvs.val.take (1#usize).val).map fun c => c.value.val.map byte) ++ [last.value.val.map byte] =
      [(cvs.val[0]'(by omega)).value.val.map byte, last.value.val.map byte] := by
    rw [h1]
    have htake1 : cvs.val.take 1 = [cvs.val[0]'(by omega)] := by
      apply List.ext_getElem
      · simp; omega
      · intro j hj1 hj2
        have hj0 : j = 0 := by simp at hj2; omega
        subst hj0; simp
    rw [htake1]; simp
  rw [hleaves_eq] at hbytes hroot
  have hbao2 : baoPreOrder (thKey th) (thFlags th)
      [(cvs.val[0]'(by omega)).value.val.map byte, last.value.val.map byte] =
      (cvs.val[0]'(by omega)).value.val.map byte ++ last.value.val.map byte := by
    have h2 : [(cvs.val[0]'(by omega)).value.val.map byte, last.value.val.map byte].length = 2 := rfl
    have := baoPreOrder_split (thKey th) (thFlags th) (r := 0)
      (leaves := [(cvs.val[0]'(by omega)).value.val.map byte, last.value.val.map byte])
      (by rw [h2]; decide) (by rw [h2]; decide)
    simpa [merkleCv_singleton, baoPreOrder_le_one] using this
  have hroot2 : merkleRoot (thKey th) (thFlags th)
      [(cvs.val[0]'(by omega)).value.val.map byte, last.value.val.map byte] =
      c2spRootBytesBytes (thKey th) (thFlags th)
        ((cvs.val[0]'(by omega)).value.val.map byte) (last.value.val.map byte) := by
    unfold merkleRoot
    have hlc : Blake3.leftCount 2 = 1 := by decide
    simp [hlc, merkleCv_singleton]
  refine ⟨h, cvs', out', hok, ?_, by rw [hroot, hroot2]⟩
  rw [hbytes, hbao2, List.append_assoc]

end B3sumVerify
