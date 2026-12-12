module

public import OAI.NumberTheory.Transcendence.Modularity.GalEC.CuspTrace
public import OAI.NumberTheory.Transcendence.Modularity.EC.Iso
import OAI.NumberTheory.Transcendence.Modularity.EC.Galois
import OAI.NumberTheory.Transcendence.Modularity.Switch.Residual
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ

/-!
# Quadratic twist at the cusp
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open Arith Arith.Local WeierstrassCurve

section Iso
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {E F : EC R}

abbrev twistIso (S : Type) [CommRing S] [Algebra R S] (E F : EC R) :=
  (E.map (algebraMap _ S)).Iso (F.map (algebraMap _ S))

def twistConj (σ : twistIso S E F) (g : S ≃ₐ[R] S) : twistIso S E F :=
  σ.mapTo g.toRingHom (map_map_gal _ g) (map_map_gal _ g)

variable (σ : twistIso S E F) (p : Nat.Primes) (g : S ≃ₐ[R] S)

private lemma tate_twist (x) :
    F.galTate p g (σ.tateEquiv p x) =
      (twistConj σ g).hom.tate p (E.galTate p g x) := by
  rw [twistConj, galTate_def, galTate_def, Iso.mapTo_hom]
  exact Hom.mapToTate_tate ..

lemma trace_twist (h : twistConj σ g = σ) :
    E.trTate p g = F.trTate p g := by
  apply trace_compatible (σ.tateEquiv p)
  intro x
  rw [tate_twist,h]
  rfl

lemma trace_twist_neg (h : twistConj σ g = σ.trans (negIso _)) :
    E.trTate p g = - F.trTate p g := by
  rw [trTate, trTate, ← map_neg]
  apply trace_compatible (σ.tateEquiv p)
  intro x
  rw [LinearMap.neg_apply, tate_twist, h, Iso.trans_hom, Hom.tate_comp,
    negIso_hom, Hom.tate_neg, Hom.tate_one, LinearMap.comp_apply,
    LinearMap.neg_apply, neg_neg]
  rfl

end Iso

namespace Equation

variable {p q : Nat.Primes}

abbrev twist (e : Equation q) (c : Cusp q) :=
  twistIso (Qpbar q) e.generic c.eqn.generic

lemma exists_twist (e : Equation q) (hj : 1 < ‖e.generic.j‖) :
    ∃ c, Nonempty (e.twist c) := by
  obtain ⟨c,hc⟩ := Cusp.of_large_j _ hj
  have h : (c.eqn.generic.1.map (algebraMap _ (Qpbar q))).j =
      (e.generic.1.map (algebraMap _ (Qpbar q))).j := by rw [map_j,map_j,hc]
  obtain ⟨w,hw⟩ := exists_variableChange_of_j_eq _ _ h
  exact ⟨c,⟨w,coe_injective hw⟩⟩

variable {e : Equation q} {c : Cusp q} (σ : e.twist c)

lemma large_j (c : Cusp q) : 1 < ‖c.eqn.generic.j‖ := by
  by_contra! hj
  have := c.eqn.delta_iff.mpr (c.eqn.delta_of_c4 hj c.c4)
  rw [c.eqn_special] at this
  simp [Δ,b₂,b₄,b₆,b₈] at this

lemma twist_neg {g} (hn : twistConj σ g ≠ σ) :
    twistConj σ g = σ.trans (negIso _) := by
  let F := c.eqn.generic.map (algebraMap _ (Qpbar q))
  have h : 1 < ‖F.j‖ := by
    change 1 < ‖(c.eqn.generic.1.map _).j‖
    rw [map_j, norm_algebraMap' _]
    exact large_j c
  have h0 : F.j ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h)
  have h1 : F.j ≠ 1728 := fun he => h.not_ge (by
    rw [he]
    exact_mod_cast IsUltrametricDist.norm_natCast_le_one (Qpbar q) 1728)
  rcases (σ.symm.trans (twistConj σ g)).refl_or_neg h0 h1 with h'|h'
  · exact absurd (by simpa [← Iso.trans_assoc] using congrArg σ.trans h') hn
  · simpa [← Iso.trans_assoc] using congrArg σ.trans h'

lemma twist_unip [TateCurveTheory] (hne : q ≠ p) :
    Recipe.Unip (e.t p) ↔ ∀ g ∈ inertia q, twistConj σ g = σ := by
  refine ⟨fun h g hg => ?_, fun h g hg =>
    (trace_twist σ p g (h _ hg)).trans (c.unip hne _ hg)⟩
  by_contra hn
  have he : e.t p g = -c.eqn.t p g := trace_twist_neg σ p g (twist_neg σ hn)
  rw [c.unip hne _ hg, h _ hg] at he
  norm_num at he

open Unram

lemma unram_change (v : VariableChange (Qpbar q))
    (h : ∀ g ∈ inertia q, v.map g.toRingHom = v) :
    ∃ w : VariableChange (unram q), w.map (algebraMap _ (Qpbar q)) = v := by
  have hu : v.u.val ∈ unram q := (mem_unram q).mpr fun _ hg =>
    congrArg (fun x => x.u.val) (h _ hg)
  have hn : (⟨v.u,hu⟩ : unram q) ≠ 0 := fun e => v.u.ne_zero (congrArg Subtype.val e)
  exact ⟨⟨Units.mk0 _ hn,
    ⟨v.r,(mem_unram q).mpr fun _ hg => congrArg VariableChange.r (h _ hg)⟩,
    ⟨v.s,(mem_unram q).mpr fun _ hg => congrArg VariableChange.s (h _ hg)⟩,
    ⟨v.t,(mem_unram q).mpr fun _ hg => congrArg VariableChange.t (h _ hg)⟩⟩,
    VariableChange.ext (Units.ext rfl) rfl rfl rfl⟩

lemma twist_c4 (he : Economical ℚ_[q] e.M)
    (h : ∀ g ∈ inertia q, twistConj σ g = σ) : IsUnit e.M.c₄ := by
  obtain ⟨w,hw⟩ := unram_change σ.c fun _ hg => congrArg Iso.c (h _ hg)
  let N := c.eqn.M.map (algebraMap ℤ_[q] (O q))
  have hN : IsUnit N.c₄ := by rw [show N = _ from rfl, map_c₄]; exact c.c4.map _
  refine (e.unram_semistable he N (.inr hN) w ?_).2 hN
  apply WeierstrassCurve.map_injective (algebraMap (unram q) (Qpbar q)).injective
  dsimp only
  rw [← map_variableChange, hw]
  exact σ.equation

open IsLocalRing

/-- Negation variable change. -/
private def negV {R : Type} [CommRing R] (W : WeierstrassCurve R) : VariableChange R :=
  ⟨-1,0,-W.a₁,-W.a₃⟩

private lemma negV_map {R S : Type} [CommRing R] [CommRing S]
    (W : WeierstrassCurve R) (i : R →+* S) :
    (negV W).map i = negV (W.map i) := by ext <;> simp [negV]

private lemma vmap_mul {R S : Type} [CommRing R] [CommRing S]
    (i : R →+* S) (v w : VariableChange R) :
    (v*w).map i = v.map i * w.map i := map_mul (VariableChange.mapHom i) v w

private theorem val_closed {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] : IsIntegrallyClosedIn R K :=
  inferInstance

/-- A change between reductions to the algebraic closure,
transforming by the same twist. -/
private lemma reduced_change (he : IsUnit e.M.c₄) :
    let E := e.reduction.map (algebraMap _ (kBar q))
    let F := c.eqn.reduction.map (algebraMap _ (kBar q))
    ∃ v : VariableChange (kBar q), v • F = E ∧
    ∀ g : GQp q,
      let w := v.map (MulSemiringAction.toRingHom _ _ g)
      (twistConj σ g = σ → w = v) ∧ (twistConj σ g ≠ σ → w = v * negV F) := by
  let i := algebraMap ℤ_[q] (OBar q)
  let j := algebraMap (OBar q) (Qpbar q)
  let r := residue (OBar q)
  have : IsIntegrallyClosedIn (OBar q) (Qpbar q) := val_closed
  have eco (e : Equation q) (hu : IsUnit e.M.c₄) : Economical (Qpbar q) (e.M.map i) :=
    economical_of_semistable _ (.inr (by rw [map_c₄]; exact hu.map _))
  obtain ⟨v,hv,h⟩ := (eco _ c.c4).change (eco _ he) σ.c σ.equation
  have red (e : Equation q) :
      e.reduction.map (algebraMap _ (kBar q)) = (e.M.map i).map r :=
    congrArg e.M.map (show (algebraMap _ (kBar q)).comp (residue ℤ_[q]) = r.comp i from
      RingHom.ext (fun _ => ResidueField.algebraMap_residue _))
  rw [red,red]
  dsimp only
  refine ⟨v.map r, by rw [map_variableChange,h], fun g => ?_⟩
  let ψ := MulSemiringAction.toRingHom _ (OBar q) g
  have aux (w : VariableChange (OBar q)) (hw : (twistConj σ g).c = w.map j) :
      (v.map r).map (MulSemiringAction.toRingHom _ (kBar q) g) = w.map r := by
    have hψ : v.map ψ = w := VariableChange.map_injective
      (IsFractionRing.injective _ (Qpbar q)) (by
        change (v.map (algebraMap (OBar q) (Qpbar q))).map g.toRingHom = _
        rw [hv]; exact hw)
    rw [← hψ, VariableChange.map_map, VariableChange.map_map]
    congr 1
  refine ⟨fun h => aux v (by rw [h]; exact hv.symm), fun hn => ?_⟩
  rw [← negV_map, ← vmap_mul]
  apply aux
  rw [twist_neg σ hn, Iso.trans_c, vmap_mul, negV_map, ← hv]
  rfl

lemma tangent_root (he : IsUnit e.M.c₄) :
    ∃ z : kBar q, ((tangentPoly e.reduction).map (algebraMap _ _)).eval z = 0 ∧
      ∀ g : GQp q, g • z = z ↔ twistConj σ g = σ := by
  let F := c.eqn.reduction.map (algebraMap _ (kBar q))
  have hF : F = ⟨1,0,0,0,0⟩ := by
    dsimp only [F]; rw [c.eqn_special]; ext <;> simp
  obtain ⟨v,hv,h⟩ := reduced_change σ he
  refine ⟨slope v 0, ?_, fun g => ?_⟩
  · have hz : (tangentPoly F).eval 0 = 0 := by
      rw [hF]; simp [tangentPoly,b₄,b₆]
    rw [← tangentPoly_map, ← hv, tangentPoly_eval_change, hz, mul_zero]
  · change MulSemiringAction.toRingHom _ _ g _ = _ ↔ _
    rw [← slope_map, map_zero]
    refine ⟨fun h0 => ?_, fun he => by rw [(h g).1 he]⟩
    by_contra hn
    unfold F at hF
    rw [(h g).2 hn, slope_mul, (slope_bijective _).1.eq_iff, hF] at h0
    simp [slope,negV] at h0

open Polynomial in
lemma tangent_split (he : IsUnit e.M.c₄) :
    (tangentPoly e.reduction).Splits ↔ twistConj σ (Frob q) = σ := by
  have hc := e.c4_iff.mpr he
  obtain ⟨z,hz,h⟩ := tangent_root σ he
  rw [← h]
  let i := algebraMap (ResidueField ℤ_[q]) (kBar q)
  constructor
  · intro hs
    have hd : (tangentPoly e.reduction).natDegree = 2 := by
      rw [tangentPoly, sub_eq_add_neg, ← map_neg]
      exact natDegree_quadratic hc
    have hn : tangentPoly e.reduction ≠ 0 := by intro h; simp [h] at hd
    obtain ⟨x,-,rfl⟩ := Multiset.mem_map.mp
      ((hs.roots_map i) ▸ (mem_roots (Polynomial.map_ne_zero hn)).mpr hz)
    obtain ⟨x,rfl⟩ := residue_surjective x
    unfold i
    rw [ResidueField.algebraMap_residue, ← ResidueField.residue_smul, smul_algebraMap]
  · intro hF
    have hb : z ∈ (⊥ : Subfield (kBar q)) := by
      rw [Subfield.mem_bot_iff_pow_eq_self _ q.val, ← (isGeoFrob_Frob q).inv_res, inv_inv,hF]
    obtain ⟨x,rfl⟩ : z ∈ i.fieldRange := (show (⊥ : Subfield (kBar q)) ≤ _ from bot_le) hb
    rw [Polynomial.eval_map_apply, map_eq_zero] at hz
    exact (tangentPoly_splits _ hc).mpr ⟨x,hz⟩

lemma fits_unbounded [TateCurveTheory] (e : Equation q)
    (he : Economical ℚ_[q] e.M) (hj : 1 < ‖e.generic.j‖) (hne : q ≠ p) :
    e.Fits p := by
  classical
  have hd : ¬ IsUnit e.M.Δ := mt e.bounded_j hj.not_ge
  obtain ⟨c,⟨σ⟩⟩ := exists_twist e hj
  by_cases hu : IsUnit e.M.c₄
  · obtain ⟨z,-,h⟩ := tangent_root σ hu
    have un : Recipe.Unip (e.t p) := (twist_unip σ hne).mpr fun g hg =>
      (h g).mp (mem_inertia.mp hg z)
    rw [Fits, red, redPair, ite_eq_right (mt e.delta_iff.mp hd), ite_eq_left (e.c4_iff.mpr hu)]
    simp only [Int.cast_zero, tangent_split σ hu]
    split
    · rename_i hF
      rw [Int.cast_one]
      exact .mul un (one_pow _) ((trace_twist σ p _ hF).trans
        ((c.trace_Frob hne).trans (one_mul _).symm))
    · rename_i hF
      rw [Int.cast_neg, Int.cast_one]
      refine .mul un neg_one_sq ((trace_twist_neg σ p _ (twist_neg σ hF)).trans ?_)
      rw [neg_one_mul]
      exact congrArg _ (c.trace_Frob hne)
  · exact e.additive hd hu (fun h => hu (twist_c4 σ he ((twist_unip σ hne).mp h)))

end Equation
end OAI.NumberTheory.Transcendence.Modularity.EC
