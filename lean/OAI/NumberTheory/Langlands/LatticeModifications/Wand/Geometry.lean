module

import OAI.NumberTheory.Langlands.Fr.FramedBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wand.ArrayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wool

/-!
# Raising tiers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wand

open Filter _root_.Topology

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}

private lemma small {d : ℝ} (hd : 0 < d) : ∀ᶠ n in atTop, gauge n ≤ d := by
  have h : Tendsto gauge atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  exact h.eventually (ge_mem_nhds hd)

-- This weak property of the chart needs no Lie hypotheses; even
-- the fallback cube (taking every point to identity) has it.
private lemma near_cube {V : Set (Offset S.n F)} (hV : V ∈ 𝓝 1) (k : CubeStyle) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ (S.chartAt k).cube t, x ∈ V := by
  by_cases h : ∃ a : S.LieChoice, a.OK
  · exact ((S.okLie_of_exists h).chartAt_ok k).near_cube (eventually_mem_set.mpr hV)
  have g : ∀ u, S.chart.atPt u ∈ V := by
    have h' : ¬ ∃ a : S.LieChoice, a.OK ∧ a.requested := fun ⟨a,h₁,_⟩ => h ⟨a,h₁⟩
    rw [FieldSetup.chart, FieldSetup.lie, dite_eq_right h', dite_eq_right h]
    exact fun _ => mem_of_mem_nhds hV
  refine .of_forall ?_
  rintro _ _ ⟨u,_,rfl⟩
  change (S.styled _).atPt u ∈ V
  cases S.tryStyle k <;> apply g

variable {r : Station I l y} {A : Badges}

private lemma shallow (hr : r.Valid U A) :
    ∀ᶠ n in atTop, ∀ᶠ i in U.f, ∀ z : A.slots, ∀ j,
      ((r.v i).tag z j).z.val - p.val ∈ Fr.ideal p (gauge n) := by
  have e : ∀ᶠ n in atTop, ∀ z : A.slots, ∀ j,
      (r.v0.tag z j).z.val - p.val ∈ Fr.ideal p (gauge n) := by
    refine eventually_all.2 fun z => eventually_all.2 fun j => ?_
    obtain ⟨d, hd, h⟩ := (r.v0.tag z j).deep
    rw [← Tags.comap_depth, Ideal.mem_comap, map_sub, map_natCast] at h
    exact (small hd).mono fun _ hn => Fr.ideal_anti hn h
  filter_upwards [e] with n hn
  refine eventually_all.2 fun z => eventually_all.2 fun j => ?_
  filter_upwards [hr.v _ z.property j (gauge n)] with i hi
  rw [← Tags.comap_depth, Ideal.mem_comap, map_sub] at hi
  rw [← sub_add_sub_cancel _ (r.v0.tag z j).z.val]
  exact add_mem hi (hn z j)

/-- Uniformly (also in width!), a hop is ready at a sufficiently enlarged tier. -/
lemma raise (hr : r.Valid U A) (m : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in atTop, ∀ᶠ i in U.f, ∀ u, 0 ≤ u → ∀ x,
      r.Hop A m (d*u) i x → Ready r A n u i x := by
  obtain ⟨V,hV,h1⟩ := exists_compact_mem_nhds (1 : Offset S.n F)
  have cubes : ∀ᶠ i in U.f, ∀ b : A, ∀ x ∈ (S.chartAt (r.x b).style).cube
      ((r.x b).side (r.micro i b)), x ∈ V :=
    eventually_all.2 fun b =>
      (((hr.flight.big _ b.property).side_small _).mono_right nhdsWithin_le_nhds).eventually
        (near_cube h1 _)
  obtain ⟨k,hk⟩ := l.tier_offset m hV
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop k, small hd, shallow hr]
    with n mn kn dn hn
  filter_upwards [cubes, hn] with i hc hi u hu x hx
  have g := hx.mono mn (mul_le_mul_of_nonneg_right dn hu)
  refine ⟨g.allows, g.anchored, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_⟩
  · have ho := hc ⟨b,hb⟩ _ (hx.allows.inside b hb)
    let z : A.slots := ⟨_, Finset.mem_image_of_mem _ hb⟩
    exact ((hk _ (hx.allows.tier z) _ ho).mono kn).label
  · exact g.clear ⟨_, Finset.mem_image_of_mem _ hb⟩ ((r.s i).side b.col)
  · exact hi ⟨_, Finset.mem_image_of_mem _ hb⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wand
