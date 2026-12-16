module
public import B3sum.TypesExternal
@[expose] public section

/-- In the parser, borrowed text is a value of valid UTF-8. Its byte
    projection is checked against the reader's actual bytes at the join.
    Share the Hash, PathBuf and I/O error carriers with the reporter. -/
abbrev parse_api.Str := String
