module

public import StableMarriageF6.F6SmallBlockTokenCapacity
public import StableMarriageF6.F6RotationSupportCI2
public import StableMarriageF6.F6ConvexWindowFull
public import StableMarriageF6.F6ConvexWindowN15
public import F6Package.Compose
public import F6Package.Execution
public import F6Package.General
public import F6Package.Layered
public import F6Package.Forbidden
public import F6Package.LowerBoundDS3
public import F6Package.Matching.Main

@[expose] public section

/-! Reviewer check: `#check` (statement) and `#print axioms` of every audited declaration.
Expected: every `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`. -/

-- HEADLINE
#check @F6Package.execution_totalAntichains_le_48
#print axioms F6Package.execution_totalAntichains_le_48
-- fallback headline (explicit capacity hypotheses instead of ConvexExecution)
#check @F6Package.support_totalAntichains_le_48
#print axioms F6Package.support_totalAntichains_le_48
-- CORE
#check @F6ConvexWindow.totalAntichains_le_48
#print axioms F6ConvexWindow.totalAntichains_le_48
#check @F6Package.linear_growth
#print axioms F6Package.linear_growth
#check @F6Package.width_two_bound
#print axioms F6Package.width_two_bound
#check @F6ConvexWindowFull.T1
#print axioms F6ConvexWindowFull.T1
#check @F6ConvexWindowFull.T2
#print axioms F6ConvexWindowFull.T2
#check @F6ConvexWindowFull.T3
#print axioms F6ConvexWindowFull.T3
#check @F6ConvexWindowFull.T4
#print axioms F6ConvexWindowFull.T4
#check @F6ConvexWindow.totalAntichains_le_46_of_six_triples
#print axioms F6ConvexWindow.totalAntichains_le_46_of_six_triples
-- BRIDGE
#check @F6RotationSupport.widthLE3_and_ci2_of_rotation_support
#print axioms F6RotationSupport.widthLE3_and_ci2_of_rotation_support
#check @F6SmallBlockTokenCapacity.TokenRun.SMALL_BLOCK_TOKEN_CAPACITIES
#print axioms F6SmallBlockTokenCapacity.TokenRun.SMALL_BLOCK_TOKEN_CAPACITIES
#check @F6SmallBlockTokenCapacity.TokenRun.SIX_SITE_INCIDENCE_OPTIONAL
#print axioms F6SmallBlockTokenCapacity.TokenRun.SIX_SITE_INCIDENCE_OPTIONAL
#check @F6Package.hmin_of_execution
#print axioms F6Package.hmin_of_execution
#check @F6Package.hcap2_of_execution
#print axioms F6Package.hcap2_of_execution
#check @F6Package.hcap3_of_execution
#print axioms F6Package.hcap3_of_execution
#check @F6Package.card_le_15_of_execution
#print axioms F6Package.card_le_15_of_execution
-- COROLLARY
#check @F6Package.layered_widthLE3
#print axioms F6Package.layered_widthLE3
#check @F6Package.layered_A3_pos
#print axioms F6Package.layered_A3_pos
#check @F6Package.layered_CI2
#print axioms F6Package.layered_CI2
#check @F6Package.layered_totalAntichains
#print axioms F6Package.layered_totalAntichains
#check @F6Package.layered_five_totalAntichains
#print axioms F6Package.layered_five_totalAntichains
#check @F6Package.ci2_iff_forbidden
#print axioms F6Package.ci2_iff_forbidden
#check @F6Package.commonInc_support_budget
#print axioms F6Package.commonInc_support_budget
#check @F6Package.commonInc_antichain_budget
#print axioms F6Package.commonInc_antichain_budget
#check @F6Package.commonInc_card_budget
#print axioms F6Package.commonInc_card_budget

-- v02 additions: unconditional lower bound (paper S8, DS_3), kernel `decide`, no `native_decide`
#check @F6Package.LowerBound.ds3_raw
#print axioms F6Package.LowerBound.ds3_raw
#print axioms F6Package.LowerBound.stab_stable
#print axioms F6Package.LowerBound.stab_inj

-- v03 additions: stage 2 (Birkhoff route)
#print axioms F6Package.Matching.lamFun_injective
#print axioms F6Package.Matching.lamFun_stable
#print axioms F6Package.Matching.exists_sup_stable
#print axioms F6Package.Matching.exists_inf_stable
#print axioms F6Package.Matching.card_eq_totalAntichains_supIrred
#print axioms F6Package.Matching.le_of_rk_lt
#print axioms F6Package.Matching.comparable_of_common
#print axioms F6Package.Matching.two_le_card_supp
#print axioms F6Package.Matching.convexExecution
#print axioms F6Package.Matching.card_le_48
#print axioms F6Package.Matching.max_stable_matchings_six_pkg
