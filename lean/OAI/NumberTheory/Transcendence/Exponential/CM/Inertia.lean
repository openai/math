module

public import OAI.NumberTheory.Transcendence.Exponential.CM.Tower
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import OAI.NumberTheory.Transcendence.Geo.Limit.BasicFacts

import OAI.NumberTheory.Transcendence.Exponential.CM.Unramified
import OAI.NumberTheory.Transcendence.Geo.Spread.UnifAGp
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import OAI.NumberTheory.Transcendence.Geo.Limit.Formal
import OAI.NumberTheory.Transcendence.Shared.PadicSpread

/-!
# Triviality on inertia, on eigendivision points

Spread to a smooth proper model. For all large p, at each place, consider
an eigenvalue of non-holomorphic type and an integer a reducing to that
eigenvalue mod the maximal ideal. Then inertia fixes any point with
f(x)=[a]x, by the inertia criterion: eigenvalues on Lie all have unit
difference with a.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open AlgebraicGeometry AGp Matrix Filter Peak Spread Arith.Local

variable {K : IntermediateField ℚ ℂ}

private theorem model [BasicFacts.{0}] {A : AGp (Sp K)} (h : A.AbVar) (f : A.End) :
    ∃ (L : Finset K),
      let R := Algebra.adjoin ℤ (L : Set K)
      ∃ (B : AGp (Sp R)) (c : Cart (Sp.map R.val.toRingHom) A B) (F : B.End),
        Smooth B.alg.π ∧ IsProper B.alg.π ∧ c.Comm c f F := by
  classical
  let S := (RingTower.fg ℤ K).spec
  obtain ⟨L,g,⟨u⟩⟩ := (spread_agp S A (by change IsFP A.alg.π; constructor)).exists
  have hm := ((u.alg.spread _ h.smooth).and
    (u.alg.spread _ h.projective)).from_scope
  obtain ⟨M,hM,hb,F,hF⟩ := (hm.and (u.spread_hom u f)).exists
  have hp := (hb ⊥).2
  exact ⟨M, _, _, _, (hb ⊥).1, @IsProjective.isProper _ _ _ hp,
    hF.comm (i := ⊥) (j := ⊤) le_top⟩

section Local
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

private def valSubring := (integers (Qpbar p)).comap ι

private lemma mem_valSubring (x) : x ∈ valSubring ι ↔ ‖ι x‖ ≤ 1 := by rfl

private lemma unit_of_norm (x : qbar) (hx : ‖ι x‖ = 1) :
    ∃ u : (valSubring ι)ˣ, u.val.val = x := by
  have : x ≠ 0 := by rintro rfl; simp at hx
  exact ⟨⟨⟨x,hx.le⟩, ⟨x⁻¹, (mem_valSubring _ _).mpr (by simp [hx])⟩,
    Subtype.ext (mul_inv_cancel₀ this), Subtype.ext (inv_mul_cancel₀ this)⟩, rfl⟩

private lemma inertia_restrict (g : GQp p) (hg : g ∈ inertia p) :
    let V := valSubring ι
    ∃ τ : V →+* V,
      V.subtype.comp τ = (resQ ι g).toAlgHom.toRingHom.comp V.subtype ∧
      (IsLocalRing.residue V).comp τ = IsLocalRing.residue V := by
  intro V
  have hym (x : V) : resQ ι g x ∈ V := by
    rw [mem_valSubring, resQ_apply]
    exact ((isometry_algHom g.toAlgHom).norm_map_of_map_zero (map_zero _) _).le.trans x.property
  let τ := ((resQ ι g).toAlgHom.toRingHom.comp V.subtype).codRestrict _ hym
  refine ⟨τ, rfl, RingHom.ext fun x => ?_⟩
  rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  intro hu
  have h := isUnit_iff_norm.mp
    (hu.map ((ι.comp V.subtype).codRestrict (integers _) (fun x => x.property)))
  change ‖ι (resQ ι g x - x.val)‖ = 1 at h
  rw [map_sub, resQ_apply] at h
  exact (mem_inertia_iff_norm.mp hg _ x.property).ne h

end Local

namespace CMTower

variable {G : GiantField} [NumberField K] {n : Type} [Fintype n] [DecidableEq n]
  (t : CMTower G K n)

private lemma split_eigen (a : ℤ) (V : ValuationSubring qbar)
    (hv : ∀ y ∈ G.giant, ∃ u : Vˣ, u.val.val = toQbar y t.r - a)
    (z : t.A.Lie (fiber K)) :
    ∃ v : (G.K →+* ℂ) → t.A.Lie (fiber K), (∑ i, v i) = z ∧
      ∀ i, ∃ u : Vˣ, (t.f - a).d _ (v i) = ((u.val.val : qbar) : ℂ) • v i := by
  obtain ⟨w,rfl⟩ : ∃ w, t.m.period w = z := by
    obtain ⟨w,rfl⟩ := t.m.real.surjective z
    exact ⟨_,t.m.period_real w⟩
  let b := embBasis t.b
  refine ⟨fun y => t.m.period (b.repr w y • b y), by rw [← map_sum, b.sum_repr], fun y => ?_⟩
  dsimp only
  rw [show b y = y ∘ t.b from embBasis_apply .., map_smul, map_smul]
  by_cases hy : y ∈ G.giant
  · obtain ⟨u,hu⟩ := hv y hy
    refine ⟨u,?_⟩
    rw [hu, smul_comm _ (b.repr w y), d_sub, d_intCast, LinearMap.sub_apply,
      t.rep.period, dualAction_mulVec, map_smul]
    simp [sub_smul, Int.cast_smul_eq_zsmul]
  · have e : t.m.period (y ∘ t.b) = 0 :=
      t.m.period_eq_zero_iff.mpr (by simpa [CMType.weight,hy] using t.pure y)
    simp [e]

public theorem eventually_fixed [BasicFacts.{0}] (x : G.K →+* ℂ) (hx : x ∉ G.giant) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p)
      (g : GQp p), g ∈ inertia p → ∀ σ : GK K, σ.val = resQ ι g →
      ∀ a : ℤ, ‖ι (toQbar x t.r) - a‖ < 1 →
      ∀ w, t.f.pt _ w = a • w → t.A.galPt σ w = w := by
  obtain ⟨L,B,c,F,_,_,hc⟩ := model t.av t.f
  have hl : ∀ᶠ p : Nat.Primes in cofinite, ∀ z ∈ L, ∀ ι : qbar →+* Qpbar p,
      inclQbar K z ∈ valSubring ι :=
    (eventually_all_finset L).mpr fun z _ =>
      (primes_eventually_norm_le_one
        (Algebra.IsAlgebraic.isAlgebraic (inclQbar K z))).mono fun _ h => h _
  have hn : ∀ᶠ p : Nat.Primes in cofinite, ∀ y ∈ G.giant, ∀ ι : qbar →+* Qpbar p,
      ‖ι (toQbar y t.r - toQbar x t.r)‖ = 1 := by
    refine eventually_all.mpr fun y => eventually_all.mpr fun hy => ?_
    have : y ≠ x := by rintro rfl; contradiction
    have hne : toQbar y t.r - toQbar x t.r ≠ 0 := fun e =>
      t.separates.ne this (congrArg Subtype.val (sub_eq_zero.mp e))
    exact (primes_eventually_norm_eq_one
      (Algebra.IsAlgebraic.isAlgebraic _) hne).mono fun _ h => h _
  filter_upwards [hl,hn] with p hv h ι g hg σ hσ a ha w hw
  obtain ⟨τ,ht,hr⟩ := inertia_restrict ι g hg
  let V := valSubring ι
  have hf : c.Comm c (t.f - a) (F - a) := by
    have e : c.liftEnd (F - a) = t.f - a := by
      rw [map_sub, map_intCast, c.liftEnd_apply, hc.liftMap_eq]
    rw [← e]
    exact c.comm_liftMap c _
  refine inertia_fixed c hf V ?_ σ τ (by rw [hσ]; exact ht) hr
    (t.split_eigen a V ?_) w ?_
  · let U := V.toSubring.comap (inclQbar K).toRingHom
    let S : Subalgebra ℤ K := { U with algebraMap_mem' := intCast_mem U }
    have e : Algebra.adjoin ℤ (L : Set K) ≤ S :=
      Algebra.adjoin_le (fun z hz => hv z hz ι)
    exact fun z => e z.property
  · intro y hy
    apply unit_of_norm
    have he := h y hy ι
    rw [← sub_add_sub_cancel (toQbar y t.r) (toQbar x t.r), map_add,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm]
    · rw [he, map_sub, map_intCast, max_eq_left ha.le]
    · rw [he, map_sub, map_intCast]
      exact ha.ne'
  · simp [hw]

end CMTower
end OAI.NumberTheory.Transcendence.Exponential
