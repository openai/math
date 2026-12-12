module

public import OAI.NumberTheory.Transcendence.Exponential.CM.Inertia

import OAI.NumberTheory.Transcendence.Exponential.CM.Division
import OAI.NumberTheory.Transcendence.Exponential.CM.Transport
import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc
import OAI.NumberTheory.Transcendence.Shared.PadicSpread

/-!
# Realization of cocharacters by inertia

At large split primes, the spectral coordinates diagonalize the action.
On inertia the anti-holomorphic half is fixed, as we see explicitly on
the division grid with the idempotent coordinates in the p-adic integers.
The other half is determined by the pairing. Thus we realize cocharacters,
including all shifts by varying the place.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open AGp Matrix Filter Arith.Local CMType CMTorus

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {n : Type} [Fintype n] [DecidableEq n] {G : GiantField}

/-- Choose an embedding into Qpbar such that algebraic numbers can be read
back with prescribed twist via an extension of our standard embedding. -/
public lemma exists_place_compatible (p : ℕ) [Fact p.Prime] (τ : GQ) :
    ∃ (ι : qbar →+* Qpbar p) (j : Qpbar p →+* ℂ),
      (∀ x : ℚ_[p], j (algebraMap _ _ x) = stdEmb p x) ∧
      (∀ x, j (ι (τ x)) = (x : ℂ)) := by
  let := (stdEmb p).toAlgebra
  let j : Qpbar p →ₐ[ℚ_[p]] ℂ := IsAlgClosed.lift
  let i : qbar →ₐ[ℚ] Qpbar p := IsAlgClosed.lift
  let a := ((j.restrictScalars ℚ).comp i).restrictNormal' qbar
  refine ⟨(i.comp a.symm.toAlgHom).toRingHom.comp
      τ.symm.toRingEquiv.toRingHom, j.toRingHom, j.commutes, fun x => ?_⟩
  change j (i (a.symm (τ.symm (τ x)))) = _
  rw [τ.symm_apply_apply]
  calc
    _ = algebraMap qbar ℂ (a (a.symm x)) :=
      (((j.restrictScalars ℚ).comp i).restrictNormal_commutes _ _).symm
    _ = _ := by rw [a.apply_symm_apply]; rfl

namespace CMTower

variable [ExpTheory] (t : CMTower G K n)

private lemma comm (p) (σ) (r) :
    Commute ((dualAction t.b r).map Rat.cast) (t.V.galC p σ).val := by
  let M := (t.V.galC p σ).val
  refine (commute_iff_mem_range t.b M).mpr ⟨spectralCoord t.b M, ?_⟩ r
  refine (spectral_eq_iff _).mpr fun x => ?_
  have h : (dualAction t.b t.r).map Rat.cast *ᵥ (M *ᵥ (x ∘ t.b)) =
      x t.r • (M *ᵥ (x ∘ t.b)) := by
    rw [mulVec_mulVec, (t.division.comm t.rep p σ).eq, ← mulVec_mulVec,
      dualAction_mulVec, mulVec_smul]
  classical
  apply (embBasis t.b).repr.injective
  ext y
  rw [map_smul, Finsupp.smul_apply, ← embBasis_apply _ x, Module.Basis.repr_self,
    Finsupp.single_apply, embBasis_apply]
  split
  · subst y; rw [smul_eq_mul, mul_one]; rfl
  · rw [smul_zero]
    have e := congrArg (fun z => (embBasis t.b).repr z y) h
    rw [← spectral_eval, repr_mulVec_spectral, map_smul, Finsupp.smul_apply, smul_eq_mul] at e
    by_contra ne
    exact ‹x ≠ y› (t.separates (mul_right_cancel₀ ne e.symm))

/-- An integral p-adic eigenvector is fixed, if points with nearby
integer eigenvalue are fixed. -/
private lemma fix_vec (p : Nat.Primes) (σ : GK K)
    (y : G.K →+* ℂ) (v : n → ℤ_[p.val]) (hv : stdEmbInt p ∘ v = y ∘ t.b)
    (r : ℤ_[p.val]) (hr : stdEmbInt p r = y t.r)
    (fix : ∀ a : ℤ, ‖r - a‖ < 1 → ∀ z, t.f.pt _ z = a • z → t.A.galPt σ z = z) :
    (t.V.galC p σ).val *ᵥ (y ∘ t.b) = y ∘ t.b := by
  let F := t.m.endZ t.integral t.f
  have eigen : F.map Int.cast *ᵥ v = r • v := by
    ext i
    apply stdEmbInt_injective
    rw [RingHom.map_mulVec, hv, OnDivision.map_intMatrix, Pi.smul_apply, smul_eq_mul,
      map_mul, hr, show (F.map Int.cast : Matrix n n ℂ) =
        (dualAction t.b t.r).map Rat.cast by
          rw [← t.rep.map_endZ t.integral]
          exact (OnDivision.map_intMatrix _ (Rat.castHom ℂ)).symm,
      dualAction_mulVec, ← hv]
    rfl
  suffices h : (t.V.gal σ).val.map (ZHat.proj p) *ᵥ v = v by
    rw [← hv]
    ext i
    exact ((stdEmbInt p).map_mulVec _ _ _).symm.trans (congrArg _ (congrFun h i))
  ext i
  refine PadicInt.ext_of_toZModPow.mp fun k => ?_
  rw [RingHom.map_mulVec]
  by_cases hk : k = 0
  · subst k
    have : Subsingleton (ZMod (p.val ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim ..
  have : Fact (1 < p.val ^ k) := ⟨one_lt_pow₀ p.property.one_lt hk⟩
  obtain ⟨d⟩ := t.division (p.val ^ k)
  let red := PadicInt.toZModPow (p := p.val) k
  let a : ℤ := (red r).val
  have ha : ↑a = red r := by simp [a]
  suffices e : (t.V.galMod (p.val ^ k) σ).val *ᵥ (red ∘ v) = red ∘ v by
    rw [show ((t.V.gal σ).val.map (ZHat.proj p)).map red = (t.V.galMod _ σ).val from
      Matrix.ext (fun _ _ => (ZHat.mod_prime_pow p k _).symm)]
    exact congrFun e i
  apply d.injective
  rw [d.gal]
  refine fix a ?_ _ ?_
  · refine lt_of_le_of_ne (PadicInt.norm_le_one _) fun e =>
      ((PadicInt.isUnit_iff.mpr e).map red).ne_zero ?_
    rw [map_sub, map_intCast, ha, sub_self]
  · rw [← d.point_end, ← d.point_zsmul]
    apply congrArg
    rw [← OnDivision.map_intMatrix F red]
    ext j
    rw [← RingHom.map_mulVec, eigen, Pi.smul_apply, smul_eq_mul, map_mul, Pi.smul_apply,
      zsmul_eq_mul, ha]
    rfl

variable [Spread.BasicFacts.{0}]

private lemma fix_spectral (τ : GQ) (x : G.K →+* ℂ) (hx : x ∉ G.giant.shift τ) :
    ∀ᶠ p : Nat.Primes in cofinite, SplitsCompletely G.K p →
      ∀ (ι : qbar →+* Qpbar p) (j : Qpbar p →+* ℂ),
        (∀ y : ℚ_[p.val], j (algebraMap _ _ y) = stdEmb p y) →
        (∀ y, j (ι (τ y)) = (y : ℂ)) →
        ∀ (g : GQp p), g ∈ inertia p → ∀ σ : GK K, σ.val = resQ ι g →
        (t.V.galC p σ).val *ᵥ (x ∘ t.b) = x ∘ t.b := by
  have int (y : G.K) := primes_eventually_padic_le_one (Algebra.IsAlgebraic.isAlgebraic y)
  filter_upwards [t.eventually_fixed (actEmb τ x) hx, int t.r,
    eventually_all.mpr (fun i => int (t.b i))] with p fix ir ib hs ι j hj he g hg σ hσ
  obtain ⟨β,hβ⟩ := hs.factor (ι.comp (toQbar (actEmb τ x)))
  have eq (y) : stdEmb p (β y) = x y := by
    rw [← hj, show algebraMap _ (Qpbar p) _ = _ from DFunLike.congr_fun hβ y]
    exact he _
  refine t.fix_vec p σ x (fun i => ⟨_,ib i β⟩) (funext fun i => eq _)
    ⟨_,ir β⟩ (eq _) (fun a ha => fix ι g hg σ hσ a ?_)
  rw [← RingHom.comp_apply, ← hβ, RingHom.comp_apply,
    ← map_intCast (algebraMap ℚ_[p.val] (Qpbar p)), ← map_sub, norm_algebraMap,
    norm_one, mul_one]
  rw [← PadicInt.coe_intCast]
  exact ha

public theorem realizes [WeilTheory] [Normal ℚ K] (τ : GQ)
    (a : ℤ) (u : ℂˣ) (hu : u.val = a) :
    ∀ᶠ p : Nat.Primes in cofinite, (K →+* ℚ_[p.val]) →
      cochar t.b (G.giant.shift τ) u ∈ (t.V.galC p).range := by
  have ha : a ≠ 0 := by rintro rfl; simp at hu
  filter_upwards [primes_eventually_isCoprime ha, eventually_all.mpr fun x =>
    eventually_all.mpr (t.fix_spectral τ x)] with p cop fix ι₀
  obtain ⟨ι,j,hj,he⟩ := exists_place_compatible p τ
  have hs := splitsCompletely_of_emb ι₀
  have unit : IsUnit (a : ℤ_[p.val]) := by
    have h := Padic.norm_intCast_eq_one_iff.mpr cop
    rw [← PadicInt.coe_intCast] at h
    exact PadicInt.isUnit_iff.mpr h
  obtain ⟨g,hg,hc⟩ := cyc_inertia_surjective p unit.unit
  let σ : GK K := ⟨resQ ι g, hs.resQ_mem ι g⟩
  obtain ⟨P,hP⟩ := exists_weil t.av (Peak.fiber K)
  refine ⟨σ, eq_cochar_of_similitude t.b _ (t.comm p σ) ((P.matrix t.m).map Rat.cast)
    (fun x => t.pure.pairing_ne ?_ ?_ x) u ?_ _ (fun x hx => fix x hx
      (hs.of_hom (IntermediateField.inclusion t.contains).toRingHom)
      ι j hj he g hg σ rfl)⟩
  · intro hz
    apply comp_basis_ne_zero t.b x
    ext; simp [hz]
  · exact polarizes_iff_real.mpr ⟨P.matrix_transpose _, P.matrix_mul_J_posDef _⟩
  · rw [mul_assoc, t.division.similitude hP, OnDivision.embed, RingHom.comp_apply,
      proj_cycHat, show σ.val = resQ ι g from rfl, cycQ_resQ, hc, unit.unit_spec, map_intCast, hu]

end CMTower
end OAI.NumberTheory.Transcendence.Exponential
