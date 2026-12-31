module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Pitch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Test
public import OAI.NumberTheory.Langlands.OrbitsRestrict
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.PrimeAssembly

/-! # Lie-level tangent stabilizers at a retained prime -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Jet Level Multiplicative

variable [HaveSpectrum] [HaveRestoration] {B : Base} [B.Valid]
    (T : Tower B) [T.Valid] (q : LieQuotient T.K)

theorem compact_stab_restored {p} (hp : p ∈ (T.restored q).retained)
    (e : B.P.Eval p) (z : (lie q).Z) :
    z • (lie q).compactPt (some p) e = (lie q).compactPt (some p) e ↔
      z ∈ Subgroup.zpowers (pitch p ((T.restored q).h p e)) := by
  let v := FinPlace.ratEquiv.symm p
  let x := T.primePt p e
  have hx : x.rational = v := T.rational_primePt p e
  have g := (T.mem_restored q p).mp hp
  have lp : Real.log v.q = logPrime p := by
    rw [v.q_rat, FinPlace.p_ratEquiv_symm]; rfl
  rw [T.liftsStab q p e z, T.restored_h q hp]
  constructor
  · rintro ⟨⟨t,k⟩,hk,rfl⟩
    have ht := (x.rational_times t.toAdd).mpr ⟨_,hk,rfl⟩
    rw [hx] at ht
    obtain ⟨j,hj⟩ := ht
    have eq : t = ofAdd (j * Real.log v.q) := by
      apply toAdd.injective
      simpa using hj.symm
    subst t
    refine Subgroup.mem_zpowers_iff.mpr ⟨j,Prod.ext ?_ ?_⟩
    · apply toAdd.injective
      rw [lp]
      simp [pitch]
    · exact g.displacement_zpow hx j hk
  · intro hz
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    have h := x.displacement_mem
    rw [hx, Place.finite_period, lp] at h
    exact ⟨_, x.D.zpow_mem h j, map_zpow _ _ _⟩

theorem compact_stab {p} (hp : p ∈ (T.motion q).retained)
    (e : B.P.Eval p) (z : (lie q).Z) :
    z • (lie q).compactPt (some p) e = (lie q).compactPt (some p) e ↔
      z ∈ Subgroup.zpowers (pitch p ((T.motion q).h p e)) := by
  rw [← T.restored_h_eq_motion q hp]
  exact T.compact_stab_restored q (T.motion_retained_subset q hp) e z

theorem pitchLaw : T.PitchRigidity q := by
  intro p hp e k hk
  obtain ⟨⟨t,y⟩,h,he⟩ := (T.liftsStab q p e _).mp hk
  change (t,q.proj y) = (ofAdd (logPrime p), k) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have hp' : p ∈ (T.restored q).retained := T.motion_retained_subset q hp
  rw [← T.restored_h_eq_motion q hp, T.restored_h q hp']
  refine ((T.mem_restored q p).mp hp').displacement_eq
    (T.rational_primePt p e) ?_
  rw [FinPlace.q_rat, FinPlace.p_ratEquiv_symm]; exact h

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
