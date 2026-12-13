module

public import LebesgueCover.CertCore

@[expose] public section

namespace C13b

theorem stage1_ok : checkStage1 = true := by decide +kernel
theorem stage2_ok : checkStage2 = true := by decide +kernel

end C13b
