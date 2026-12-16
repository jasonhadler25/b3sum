module
public import Aeneas
@[expose] public section
namespace manifest_api

/-- Opaque reader error identity. Its kind is observed separately. -/
structure core.io.error.Error where
  token : Nat

/-- Only success vs failure of validation is observed. -/
abbrev core.str.error.Utf8Error := Unit

end manifest_api
