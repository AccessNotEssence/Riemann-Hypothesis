import RiemannHypothesis.Step1GodelCTC

namespace RiemannHypothesis.Step2WindingOperator

open RiemannHypothesis.Step1GodelCTC

/-- Discrete winding operator indexed by `ℤ ≅ π₁(S¹)`
    (whose full cubical homotopy identity `ΩS¹ ≡ ℤ` is formalized in `cubical/`). -/
structure WindingStringOperator where
  windingNumber : ℤ
  deriving DecidableEq, Repr

/-- Monoidal composition of winding sectors (`W₁ ∘ W₂`). -/
def WindingStringOperator.comp (w₁ w₂ : WindingStringOperator) : WindingStringOperator :=
  ⟨w₁.windingNumber + w₂.windingNumber⟩

/-- Trivial winding sector (`0 ∈ ℤ`). -/
def WindingStringOperator.zero : WindingStringOperator := ⟨0⟩

/-- Orientation-reversed winding sector (`-n ∈ ℤ`). -/
def WindingStringOperator.dual (w : WindingStringOperator) : WindingStringOperator :=
  ⟨-w.windingNumber⟩

/-- Action of the winding operator on universal-cover homology sheets. -/
def applySheetShift (w : WindingStringOperator) (sheet : ℤ) : ℤ :=
  sheet + w.windingNumber

theorem applySheetShift_comp (w₁ w₂ : WindingStringOperator) (sheet : ℤ) :
    applySheetShift w₁ (applySheetShift w₂ sheet) =
      applySheetShift (w₁.comp w₂) sheet := by
  simp only [applySheetShift, WindingStringOperator.comp]
  ring

theorem applySheetShift_dual_cancel (w : WindingStringOperator) (sheet : ℤ) :
    applySheetShift w.dual (applySheetShift w sheet) = sheet := by
  simp only [applySheetShift, WindingStringOperator.dual]
  ring

/-- Hilbert–Pólya spectral frequency embedding `γ ↦ 1/2 + iγ`. -/
noncomputable def hilbertPolyaEmbedding (γ : ℝ) : ℂ :=
  ⟨1 / 2, γ⟩

@[simp]
theorem hilbertPolyaEmbedding_re (γ : ℝ) :
    (hilbertPolyaEmbedding γ).re = 1 / 2 := rfl

@[simp]
theorem hilbertPolyaEmbedding_im (γ : ℝ) :
    (hilbertPolyaEmbedding γ).im = γ := rfl

/-- Every Hilbert–Pólya frequency `1/2 + iγ` is a strict fixed point of `criticalInvolution`. -/
theorem hilbertPolyaEmbedding_fixed (γ : ℝ) :
    criticalInvolution (hilbertPolyaEmbedding γ) = hilbertPolyaEmbedding γ :=
  (fixed_iff_critical_line (hilbertPolyaEmbedding γ)).mpr rfl

/-- The spectral frequency map `γ ↦ 1/2 + iγ` is injective. -/
theorem hilbertPolyaEmbedding_injective : Function.Injective hilbertPolyaEmbedding := by
  intro γ₁ γ₂ h
  exact congrArg Complex.im h

end RiemannHypothesis.Step2WindingOperator
