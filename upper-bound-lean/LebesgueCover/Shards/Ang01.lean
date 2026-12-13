module

public import LebesgueCover.CertCore
public import LebesgueCover.Data.SPoly
public import LebesgueCover.Data.AngTable

@[expose] public section

namespace C13b

theorem s_poly_tagged_ok : S_POLY_TAGGED.all (fun p => checkSPolyTaggedPlane p.1 p.2) = true := by decide +kernel
theorem s_poly_verts_ok : (checkExactPolyVerts S_POLY_PLANES).2 = true ∧ (checkExactPolyVerts S_POLY_PLANES).1 = S_POLY_VERTS := by decide +kernel
theorem ang_table_shard_01_ok : ((ANG_TABLE.drop 0).take 504).all (checkAngEntry S_POLY_PLANES S_POLY_VERTS) = true := by decide +kernel

end C13b
