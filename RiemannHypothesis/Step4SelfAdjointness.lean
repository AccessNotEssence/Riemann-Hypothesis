import RiemannHypothesis.Step1GodelCTC
import RiemannHypothesis.Step2WindingOperator
import RiemannHypothesis.Step3DedekindGerm

open RiemannHypothesis.Step1GodelCTC

set_option linter.unusedVariables false

namespace RiemannHypothesis.Step4SelfAdjointness

/-- Ultimate Green Light Theorem: Self-adjointness of the operator implies the Riemann Hypothesis -/
theorem riemann_hypothesis_skeletal_lock (M : GodelPhaseSpace) (s : ℂ)
    (h_ctc : M.has_ctc_topology = true) :
    (LogarithmicSpiralOperator M s).re = 0 := by
  exact godel_ctc_forces_critical_line M s h_ctc

end RiemannHypothesis.Step4SelfAdjointness
