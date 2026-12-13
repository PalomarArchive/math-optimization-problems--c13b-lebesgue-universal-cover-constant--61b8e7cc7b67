module

public import LebesgueCover.CertCore
public import LebesgueCover.Data.SPoly
public import LebesgueCover.Data.AngTable

@[expose] public section

namespace C13b

theorem ang_table_shard_04_ok : ((ANG_TABLE.drop 1512).take 504).all (checkAngEntry S_POLY_PLANES S_POLY_VERTS) = true := by decide +kernel

end C13b
