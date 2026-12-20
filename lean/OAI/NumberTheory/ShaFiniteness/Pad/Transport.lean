module

public import OAI.NumberTheory.ShaFiniteness.Pad.Defs
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.Topology.Algebra.UniformRing

/-!
# Transporting extensions of finite places
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits Polynomial IntermediateField

variable {p : Nat.Primes}

lemma exists_coe_padicAlgCl {x : Cp p} (hx : IsAlgebraic ℚ_[p.val] x) :
    ∃ z : PadicAlgCl p.val, algebraMap _ _ z = x := by
  have h : x ∈ algebraicClosure (PadicAlgCl p.val) (Cp p) :=
    mem_algebraicClosure_iff.mpr (hx.tower_top _)
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure _ _)] at h
  exact h

open UniformSpace in
lemma cp_isometry {x y : Cp p} (hx : IsAlgebraic ℚ_[p.val] x) (h : IsConjRoot ℚ_[p.val] x y) :
    ∃ f : Cp p ≃+* Cp p, Isometry f ∧ f x = y := by
  have hy := (h.isIntegral_iff.mp hx.isIntegral).isAlgebraic
  obtain ⟨x,rfl⟩ := exists_coe_padicAlgCl hx
  obtain ⟨y,rfl⟩ := exists_coe_padicAlgCl hy
  have h' : IsConjRoot ℚ_[p.val] y x :=
    (isConjRoot_algHom_iff (IsScalarTower.toAlgHom _ _ (Cp p))).mp h.symm
  obtain ⟨σ,rfl⟩ := h'.exists_algEquiv
  have iso (τ : Gal(PadicAlgCl p.val/ℚ_[p.val])) : Isometry τ :=
    AddMonoidHomClass.isometry_of_norm _ fun z => (spectralNorm_eq_of_equiv τ z).symm
  exact ⟨Completion.mapRingEquiv σ.toRingEquiv
    (iso σ).continuous (iso σ.symm).continuous,
    (iso σ).completion_map, Completion.map_coe (iso σ).uniformContinuous x⟩

/-- The isometry type of an algebraic number determines its conjugacy
class over the local field. -/
lemma cp_transport {K : Type} [Field K] [NumberField K]
    (v w : FinEmb K p) (h : ∀ x, ‖v x‖ = ‖w x‖) :
    ∃ f : Cp p ≃+* Cp p, Isometry f ∧ ∀ x, f (v x) = w x := by
  -- Graph closure contains pairs of evaluations of a single local polynomial.
  let G := (v.prod w).range
  let S := G.topologicalClosure
  have norm_eq {z} (hz : z ∈ S) : ‖z.1‖ = ‖z.2‖ :=
    closure_minimal (by rintro _ ⟨x,rfl⟩; exact h x)
      (isClosed_eq continuous_fst.norm continuous_snd.norm) hz
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ K
  let x := v pb.gen
  let y := w pb.gen
  have hm (P : ℚ_[p.val][X]) : (aeval x P, aeval y P) ∈ S := by
    induction P using Polynomial.induction_on with
    | add P Q u t => rw [map_add, map_add]; exact without_expected_type S.add_mem u t
    | monomial n a ha =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval y), aeval_X, aeval_X]
      exact without_expected_type S.mul_mem ha (show (x,y) ∈ S from G.le_topologicalClosure ⟨pb.gen,rfl⟩)
    | C a =>
      rw [aeval_C, aeval_C]
      refine (Padic.denseRange_ratCast _).induction_on a
        (isClosed_closure.preimage ((continuous_algebraMap _ _).prodMk
          (continuous_algebraMap _ _))) ?_
      intro r
      rw [map_ratCast]
      exact G.le_topologicalClosure ⟨r,Prod.ext (map_ratCast v r) (map_ratCast w r)⟩
  have hx : IsAlgebraic ℚ_[p.val] x :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) pb.gen).map
      v.toRatAlgHom).isAlgebraic.tower_top _
  have hxy : IsConjRoot ℚ_[p.val] x y := by
    rw [isConjRoot_iff_aeval_eq_zero hx.isIntegral, ← norm_eq_zero]
    exact (norm_eq (hm (minpoly _ x))).symm.trans (by simp)
  obtain ⟨f,hf,e⟩ := cp_isometry hx hxy
  refine ⟨f,hf,DFunLike.congr_fun (show (f.toRingHom.comp v).toRatAlgHom =
    w.toRatAlgHom from pb.algHom_ext e)⟩

lemma Pad.absTransport (K : Amb) [NumberField K] (e e' : Pad p)
    (h : ∀ x ∈ K, ‖e x‖ = ‖e' x‖) :
    ∃ g : AutC, Fixes g K ∧ ∀ z, ‖e' (g z)‖ = ‖e z‖ := by
  obtain ⟨f,hf,h⟩ := cp_transport (padRes K e) (padRes K e') (fun x => h _ x.property)
  refine ⟨(e.trans f).trans e'.symm, fun x hx => ?_, fun z => ?_⟩
  · exact e'.injective ((e'.apply_symm_apply _).trans (h ⟨x,hx⟩))
  · change ‖e' (e'.symm (f (e z)))‖ = _
    rw [e'.apply_symm_apply, hf.norm_map_of_map_zero (map_zero _)]

lemma apply_padMap (e : Pad p) (x : ℚ_[p.val]) : e (padMap e x) = algebraMap _ _ x :=
  e.apply_symm_apply _

lemma padMap_mem (e : Pad p) (x : ℚ_[p.val]) : padMap e x ∈ padQ e := ⟨x,rfl⟩

lemma fixes_padQ {e : Pad p} {g : AutC} :
    Fixes g (padQ e) ↔ ∀ x, g (padMap e x) = padMap e x :=
  ⟨fun h x => h _ (padMap_mem _ _), by rintro h _ ⟨x,rfl⟩; exact h x⟩

lemma padMap_eq {e e' : Pad p} (h : ∀ z, ‖e z‖ = ‖e' z‖) : padMap e = padMap e' := by
  have hc : Continuous (e.symm.trans e') :=
    (AddMonoidHomClass.isometry_of_norm (e.symm.trans e') fun x =>
      (h (e.symm x)).symm.trans
      (congrArg norm (e.apply_symm_apply x))).continuous
  ext x
  apply e'.injective
  rw [apply_padMap]
  change (e.symm.trans e') (algebraMap _ _ x) = _
  exact (Padic.denseRange_ratCast _).induction_on x (isClosed_eq
    (hc.comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _))
      (fun q => by rw [map_ratCast, map_ratCast])

lemma padQ_eq {e e' : Pad p} (h : ∀ z, ‖e z‖ = ‖e' z‖) : padQ e = padQ e' := by
  unfold padQ
  rw [padMap_eq h]

lemma Pad.fixes_of_norm_eq {e e' : Pad p} (h : ∀ z, ‖e z‖ = ‖e' z‖) :
    Fixes (e.trans e'.symm) (padQ e) := by
  rw [fixes_padQ]
  intro x
  change e'.symm (e _) = _
  rw [apply_padMap, padMap_eq h]
  rfl

/-- Algebraic over the local field. -/
def padAlg (e : Pad p) : Amb :=
  ((algebraicClosure ℚ_[p.val] (Cp p)).restrictScalars ℚ).comap e.toRingHom.toRatAlgHom

lemma mem_padAlg {e : Pad p} {x : ℂ} :
    x ∈ padAlg e ↔ IsAlgebraic ℚ_[p.val] (e x) :=
  mem_algebraicClosure_iff

lemma padQ_le (e : Pad p) : padQ e ≤ padAlg e := by
  rintro _ ⟨x,rfl⟩
  change padMap e x ∈ _
  rw [mem_padAlg, apply_padMap, ← mem_algebraicClosure_iff]
  exact IntermediateField.algebraMap_mem _ _

lemma alg_le_padAlg (e : Pad p) : alg ≤ padAlg e := by
  intro x hx
  rw [mem_padAlg]
  exact ((mem_algebraicClosure_iff.mp hx).isIntegral.map
    e.toRingHom.toRatAlgHom).isAlgebraic.tower_top _

lemma Fixes.cp_conj {e : Pad p} {g : AutC} (hg : Fixes g (padQ e)) (x : ℂ) :
    IsConjRoot ℚ_[p.val] (e x) (e (g x)) := by
  let σ : Gal(Cp p/ℚ_[p.val]) :=
    { e.symm.trans (g.trans e) with
      commutes' := fun y => show e (g (padMap e y)) = _ by
        rw [fixes_padQ.mp hg, apply_padMap] }
  have : σ (e x) = e (g x) := congrArg (fun z => e (g z)) (e.symm_apply_apply _)
  exact this ▸ isConjRoot_of_algEquiv _ σ

lemma Fixes.map_mem_padAlg {e : Pad p} {g : AutC} (hg : Fixes g (padQ e))
    {x} (hx : x ∈ padAlg e) : g x ∈ padAlg e :=
  mem_padAlg.mpr ((hg.cp_conj x).isIntegral_iff.mp
    (mem_padAlg.mp hx).isIntegral).isAlgebraic

lemma Fixes.pad_norm {e : Pad p} {g : AutC} (hg : Fixes g (padQ e))
    {x} (hx : x ∈ padAlg e) : ‖e (g x)‖ = ‖e x‖ := by
  obtain ⟨f,hf,h⟩ := cp_isometry (mem_padAlg.mp hx) (hg.cp_conj x)
  rw [← h]
  exact hf.norm_map_of_map_zero (map_zero f) _

end OAI.NumberTheory.ShaFiniteness
