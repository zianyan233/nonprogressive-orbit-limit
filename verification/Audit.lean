module

import FixedDirac

/- Optional independent downstream consumer; not a seventh verified project module. -/

#check @KMRR41.X
#check @KMRR41.Quad
#check @KMRR41.start
#check @KMRR41.H
#check @KMRR41.m
#check @KMRR41.phi
#check @KMRR41.phi_nonempty
#check @KMRR41.phi_positive
#check @KMRR41.phi_card
#check @KMRR41.overlap
#check @KMRR41.overlap_card
#check @KMRR41.folner
#check @KMRR41.m_pos
#check @KMRR41.m_succ
#check @KMRR41.H_succ
#check @KMRR41.H_bound
#check @KMRR41.stage_gap
#check @KMRR41.internal_gaps
#check @KMRR41.inside
#check @KMRR41.unique_stage
#check @KMRR41.place
#check @KMRR41.paint
#check @KMRR41.paint_stage
#check @KMRR41.copy_one
#check @KMRR41.zero_two
#check @KMRR41.one_three
#check @KMRR41.shift
#check @KMRR41.raw
#check @KMRR41.model
#check @KMRR41.agreeAt
#check @KMRR41.transport
#check @KMRR41.readsOne
#check @KMRR41.readsFour
#check @KMRR41.hit
#check @KMRR41.freq
#check @KMRR41.exact_count
#check @KMRR41.model_continuous
#check @KMRR41.model_reads
#check @KMRR41.law
#check @KMRR41.law_probability
#check @KMRR41.sourceGeneric
#check @KMRR41.phiGeneric
#check @KMRR41.jointLimit
#check @KMRR41.joint_limit
#check @KMRR41.phi_generic
#check @KMRR41.gate
#check @KMRR41.box
#check @KMRR41.back
#check @KMRR41.progressive
#check @KMRR41.gate_clopen
#check @KMRR41.shift_continuous
#check @KMRR41.box_clopen
#check @KMRR41.back_clopen
#check @KMRR41.B
#check @KMRR41.C
#check @KMRR41.positive_box_identity
#check @KMRR41.no_return
#check @KMRR41.not_progressive
#check @KMRR41.raw_counterexample_core
#check @KMRR41.Windows.empirical
#check @KMRR41.Windows.empirical_apply
#check @KMRR41.Windows.empirical_probability
#check @KMRR41.Windows.ClosedBound
#check @KMRR41.Windows.Same
#check @KMRR41.Windows.shell
#check @KMRR41.Windows.subset_shell
#check @KMRR41.Windows.shell_antitone
#check @KMRR41.Windows.shell_clopen
#check @KMRR41.Windows.DetectsLimits
#check @KMRR41.Windows.iInter_shell
#check @KMRR41.Windows.closed_of_windows
#check @KMRR41.samples
#check @KMRR41.samples_probability
#check @KMRR41.samples_eval
#check @KMRR41.samples_closed
#check @KMRR41.leftShift
#check @KMRR41.orbit
#check @KMRR41.orbit_eq_shift
#check @KMRR41.iteratedRaw
#check @KMRR41.iteratedRaw_eq_raw
#check @KMRR41.four
#check @KMRR41.four_eq
#check @KMRR41.four_continuous
#check @KMRR41.four_detects
#check @KMRR41.joint_closed
#check @KMRR41.phi_closed
#check @KMRR41.raw_closed_counterexample
#check @KMRR41.Direct.D
#check @KMRR41.Direct.L
#check @KMRR41.Direct.J
#check @KMRR41.Direct.signed
#check @KMRR41.Direct.J_nn
#check @KMRR41.Direct.L_le
#check @KMRR41.Direct.L_finite
#check @KMRR41.Direct.of_J
#check @KMRR41.Direct.pack
#check @KMRR41.Direct.charge
#check @KMRR41.Direct.erase_one
#check @KMRR41.Direct.slices
#check @KMRR41.Direct.upper_cell
#check @KMRR41.Direct.upper_drop
#check @KMRR41.Direct.upper
#check @KMRR41.Direct.J_pair
#check @KMRR41.Direct.positive_test
#check @KMRR41.Direct.integral_positive
#check @KMRR41.Direct.any_positive_part
#check @KMRR41.Direct.WeakTests
#check @KMRR41.Direct.tests_of_closed
#check @KMRR41.Direct.raw_integral_counterexample
#check @KMRR41.Direct.Prob
#check @KMRR41.Direct.Test
#check @KMRR41.Direct.evaluate
#check @KMRR41.Direct.weakTopology
#check @KMRR41.Direct.weak_iff
#check @KMRR41.Direct.probSamples
#check @KMRR41.Direct.raw_initial_counterexample
#check @KMRR41.FixedDirac.z
#check @KMRR41.FixedDirac.a
#check @KMRR41.FixedDirac.μ
#check @KMRR41.FixedDirac.space
#check @KMRR41.FixedDirac.gate_mass
#check @KMRR41.FixedDirac.fixed_source
#check @KMRR41.FixedDirac.fixed
#check @KMRR41.FixedDirac.preserves
#check @KMRR41.FixedDirac.zero_one
#check @KMRR41.FixedDirac.atomic_rect
#check @KMRR41.FixedDirac.exact_mix
#check @KMRR41.FixedDirac.strong_mix
#check @KMRR41.FixedDirac.Square
#check @KMRR41.FixedDirac.square_exists
#check @KMRR41.FixedDirac.square_unique
#check @KMRR41.FixedDirac.square_ergodic
#check @KMRR41.FixedDirac.independent_square
#check @KMRR41.FixedDirac.approaches
#check @KMRR41.FixedDirac.forward_full
#check @KMRR41.FixedDirac.outside
#check @KMRR41.FixedDirac.limit_dirac
#check @KMRR41.FixedDirac.explicit_k_three

#print axioms KMRR41.phi_nonempty
#print axioms KMRR41.phi_positive
#print axioms KMRR41.phi_card
#print axioms KMRR41.overlap
#print axioms KMRR41.overlap_card
#print axioms KMRR41.folner
#print axioms KMRR41.m_pos
#print axioms KMRR41.m_succ
#print axioms KMRR41.H_succ
#print axioms KMRR41.H_bound
#print axioms KMRR41.stage_gap
#print axioms KMRR41.internal_gaps
#print axioms KMRR41.unique_stage
#print axioms KMRR41.paint_stage
#print axioms KMRR41.copy_one
#print axioms KMRR41.zero_two
#print axioms KMRR41.one_three
#print axioms KMRR41.transport
#print axioms KMRR41.exact_count
#print axioms KMRR41.model_continuous
#print axioms KMRR41.model_reads
#print axioms KMRR41.law_probability
#print axioms KMRR41.joint_limit
#print axioms KMRR41.phi_generic
#print axioms KMRR41.gate_clopen
#print axioms KMRR41.shift_continuous
#print axioms KMRR41.box_clopen
#print axioms KMRR41.back_clopen
#print axioms KMRR41.positive_box_identity
#print axioms KMRR41.no_return
#print axioms KMRR41.not_progressive
#print axioms KMRR41.raw_counterexample_core
#print axioms KMRR41.Windows.empirical_apply
#print axioms KMRR41.Windows.empirical_probability
#print axioms KMRR41.Windows.subset_shell
#print axioms KMRR41.Windows.shell_antitone
#print axioms KMRR41.Windows.shell_clopen
#print axioms KMRR41.Windows.iInter_shell
#print axioms KMRR41.Windows.closed_of_windows
#print axioms KMRR41.samples_probability
#print axioms KMRR41.samples_eval
#print axioms KMRR41.samples_closed
#print axioms KMRR41.orbit_eq_shift
#print axioms KMRR41.iteratedRaw_eq_raw
#print axioms KMRR41.four_eq
#print axioms KMRR41.four_continuous
#print axioms KMRR41.four_detects
#print axioms KMRR41.joint_closed
#print axioms KMRR41.phi_closed
#print axioms KMRR41.raw_closed_counterexample
#print axioms KMRR41.Direct.J_nn
#print axioms KMRR41.Direct.L_le
#print axioms KMRR41.Direct.L_finite
#print axioms KMRR41.Direct.of_J
#print axioms KMRR41.Direct.pack
#print axioms KMRR41.Direct.charge
#print axioms KMRR41.Direct.erase_one
#print axioms KMRR41.Direct.slices
#print axioms KMRR41.Direct.upper_cell
#print axioms KMRR41.Direct.upper_drop
#print axioms KMRR41.Direct.upper
#print axioms KMRR41.Direct.J_pair
#print axioms KMRR41.Direct.positive_test
#print axioms KMRR41.Direct.integral_positive
#print axioms KMRR41.Direct.any_positive_part
#print axioms KMRR41.Direct.tests_of_closed
#print axioms KMRR41.Direct.raw_integral_counterexample
#print axioms KMRR41.Direct.weak_iff
#print axioms KMRR41.Direct.raw_initial_counterexample
#print axioms KMRR41.FixedDirac.space
#print axioms KMRR41.FixedDirac.gate_mass
#print axioms KMRR41.FixedDirac.fixed_source
#print axioms KMRR41.FixedDirac.fixed
#print axioms KMRR41.FixedDirac.preserves
#print axioms KMRR41.FixedDirac.zero_one
#print axioms KMRR41.FixedDirac.atomic_rect
#print axioms KMRR41.FixedDirac.exact_mix
#print axioms KMRR41.FixedDirac.strong_mix
#print axioms KMRR41.FixedDirac.square_exists
#print axioms KMRR41.FixedDirac.square_unique
#print axioms KMRR41.FixedDirac.square_ergodic
#print axioms KMRR41.FixedDirac.independent_square
#print axioms KMRR41.FixedDirac.approaches
#print axioms KMRR41.FixedDirac.forward_full
#print axioms KMRR41.FixedDirac.outside
#print axioms KMRR41.FixedDirac.limit_dirac
#print axioms KMRR41.FixedDirac.explicit_k_three

open Filter MeasureTheory KMRR41 KMRR41.Direct KMRR41.FixedDirac
open scoped Topology ENNReal

example :
    CompactSpace X ∧ BorelSpace X ∧ TopologicalSpace.IsCompletelyMetrizableSpace X ∧
    IsProbabilityMeasure μ ∧
    MeasurePreserving (leftShift : X → X) μ μ ∧
    (∀ U : Set X, μ U = 0 ∨ μ U = 1) ∧
    (∀ U V : Set X, Tendsto (fun r : ℕ => μ (U ∩ ((leftShift : X → X)^[r] ⁻¹' V)))
      atTop (𝓝 (μ U * μ V))) ∧
    (∀ N, (phi N).Nonempty ∧ ∀ n ∈ phi N, 0 < n) ∧
    Tendsto (fun N : ℕ => (((phi N).image Nat.succ ∩ phi N).card : ℝ) / (phi N).card)
      atTop (𝓝 1) ∧
    Tendsto (probSamples (orbit a)) atTop
      (@nhds _ (weakTopology X) ⟨μ, inferInstance⟩) ∧
    Tendsto (probSamples (iteratedRaw a)) atTop
      (@nhds _ (weakTopology Quad) ⟨law a μ, law_probability a μ⟩) ∧
    law a μ B = 1 ∧ (∀ r : ℕ, law a μ (B ∩ C r) = 0) ∧ ¬ progressive (law a μ) :=
  KMRR41.FixedDirac.explicit_k_three
