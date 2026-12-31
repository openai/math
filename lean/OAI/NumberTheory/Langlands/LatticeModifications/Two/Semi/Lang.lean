module

public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Semi.Family
public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralLang

import OAI.NumberTheory.Langlands.LatticeModifications.StepBC
import OAI.Algebra.Langlands.SpanSquare
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import OAI.NumberTheory.Langlands.HasRank.Spanning

/-!
# Family frame of a Witt portrait; portraits by Lang

We use integral Lang to get a reference lattice as in `witt_interval`.
-/

@[expose] public section
noncomputable section
open Function

namespace OAI.NumberTheory.Langlands.LatticeModifications.Two.Semi
open Generate Return

attribute [local instance] wittPower
  RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {p n : ℕ} [Fact p.Prime] {k V : Type} [Field k] [CharP k p] [PerfectRing k p]
    [AddCommGroup V] [Module (WittVector p k) V]
    (f : V ≃ₛₗ[(WittVector.frobeniusEquiv p k : WittVector p k →+* WittVector p k)] V)
    {L M : Submodule (WittVector p k) V}

lemma sigma :
    (WittVector.frobeniusEquiv p k : WittVector p k →+* WittVector p k) =
      WittVector.map (AG.pfrob k p) :=
  WittVector.frobenius_eq_map_frobenius p

abbrev Base (k : Type) [Field k] := CommAlgCat.of k k

/-- Same φ, expressing Witt Frobenius by `WittVector.map` for compatibility with
the family API. -/
def phi : Fr p (Base k) V where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := (f.map_smulₛₗ r x).trans (congrArg (· • f x) (DFunLike.congr_fun sigma r))

lemma phi_bc : IsBC (phi f) := by
  change IsBC (σ := WittVector.map (AG.pfrob k p)) (phi f)
  have : RingHomCompTriple
      ((WittVector.frobeniusEquiv p k).symm : WittVector p k →+* WittVector p k)
      (WittVector.map (AG.pfrob k p)) (.id _) := by
    rw [← sigma]
    exact ⟨RingHom.ext fun x => (WittVector.frobeniusEquiv p k).apply_symm_apply x⟩
  intro P _ _ g
  refine ⟨g.comp f.symm.toLinearMap, fun x => ?_, fun _ u => LinearMap.ext fun x => ?_⟩
  · exact congrArg g (f.symm_apply_apply x)
  · exact (DFunLike.congr_arg _ (f.apply_symm_apply x).symm).trans (u (f.symm x))

variable {f}
    (T : Portrait p n (p : WittVector p k) WittVector.constantCoeff L f)

def frame : Frame p n (Base k) V where
  top := L
  lattice := T.top
  red := T.red
  basis := by
    have b := isBC_toChange (res p k) L
    rw [b.iff_bijective_lift]
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x; obtain ⟨x, rfl⟩ := T.leg.surj_change x
      rw [b.lift_apply, T.ker, T.leg.change_eq_zero]
      rintro ⟨y, hy, e⟩
      exact ⟨⟨y, hy⟩, Subtype.ext e⟩
    · intro y; obtain ⟨x, rfl⟩ := T.surj y
      exact ⟨_, b.lift_apply _ x⟩

theorem launch : Shift (frame T) (frame T) (phi f) where
  bc := phi_bc f
  span := by
    refine le_antisymm (spanMap_le.mpr (fun x hx => T.stable.le ⟨x, hx, rfl⟩)) ?_
    intro x hx
    obtain ⟨y, hy, e⟩ := T.stable.ge hx
    exact e ▸ mem_spanMap hy
  coord := fun x y e => T.power x y e

variable (f)

section

variable {R H : Type} [CommRing R] [AddCommGroup H] [Module R H]

/-- Span by fixed vectors, using the row convention for matrix Lang. -/
private theorem spans (b : Module.Basis (Fin n) R H)
    {σ : R →+* R} (g : H →ₛₗ[σ] H) (hg : Surjective g)
    (lang : ∀ B : (Matrix (Fin n) (Fin n) R)ˣ,
      ∃ X : (Matrix (Fin n) (Fin n) R)ˣ, X.val = X.val.map σ * B.val)
    (S : Submodule R H) (s : ∀ x, g x = x → x ∈ S) (v : H) :
    v ∈ S := by
  let B : Matrix (Fin n) (Fin n) R := Matrix.of fun i => b.repr (g (b i))
  have eval (c : Fin n → R) (j) :
      b.repr (g (∑ i, c i • b i)) j = ∑ i, σ (c i) * B i j := by
    simp [map_smulₛₗ, B]
  have unit : IsUnit B := by
    choose w hw using fun i => hg (b i)
    refine IsUnit.of_mul_eq_one_right
      (Matrix.of fun i j => σ (b.repr (w i) j)) ?_
    ext i j
    rw [Matrix.mul_apply]
    exact (eval (b.repr (w i)) j).symm.trans (by
      rw [b.sum_repr, hw, b.repr_self_apply, Matrix.one_apply])
  obtain ⟨X, e⟩ := lang unit.unit
  rw [unit.unit_spec] at e
  let w (i) := ∑ j, X.val i j • b j
  have coord (i j) : b.repr (w i) j = X.val i j := by
    simp [w, Finsupp.single_apply]

  have mem (i) : w i ∈ S := by
    apply s
    apply b.repr.injective
    ext j
    rw [coord]
    exact (eval (X.val i) j).trans (congrArg (fun M => M i j) e.symm)
  have c (i) : b i ∈ S := by
    have h : ∑ l, X⁻¹.val i l • w l = b i := by
      apply b.repr.injective
      ext j
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, coord,
        smul_eq_mul]
      rw [← Matrix.mul_apply, Units.inv_mul, Matrix.one_apply, b.repr_self_apply]
    rw [← h]
    exact S.sum_mem (fun _ _ => S.smul_mem _ (mem _))
  rw [← b.sum_repr v]
  exact S.sum_mem (fun _ _ => S.smul_mem _ (c _))

end

theorem generated [IsAlgClosed k] [IntegralLang p n Unit]
    (lat : IsLattice (p : WittVector p k) n L)
    (onto : turn f L = L) : Gen f L := by
  obtain ⟨b⟩ := HasRank.local_basis (ι := Fin n) (M := L)
    (R := WittVector p k) (by simpa using lat.hasRank)
  let g := f.toLinearMap.restrict (p := L) (q := L)
    (fun x hx => onto.le ⟨x, hx, rfl⟩)
  have sur : Surjective g := by
    intro y
    obtain ⟨x, hx, e⟩ := onto.ge y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  intro x hx
  refine spans b g sur ?_ ((wall f L).comap L.subtype)
    (fun v e => add_wall v.2 (congrArg Subtype.val e)) ⟨x, hx⟩
  intro B
  obtain ⟨X, e⟩ := IntegralLang.gauge (.refl Unit) (fun _ => B)
  exact ⟨X (), by rw [sigma]; exact congrArg (fun x => (x ()).val) e⟩

/-! ## Passing to geometric fields

To apply the portraits over geometric fields, it can be useful to
spell out the scalar extension of semilinear data.
-/

namespace Extend

open Algebra.Langlands

private theorem lift {R S H N : Type} [CommRing R] [CommRing S]
    [AddCommGroup H] [AddCommGroup N] [Module R H] [Module S N]
    (a : R ≃+* R) (b : S ≃+* S)
    (φ : H ≃ₛₗ[(a : R →+* R)] H)
    {g : R →+* S} (e : (b : S →+* S).comp g = g.comp a)
    {u : H →ₛₗ[g] N} (h : IsBC u) :
    ∃ ψ : N ≃ₛₗ[(b : S →+* S)] N, ∀ x, ψ (u x) = u (φ x) := by
  have i : (b.symm : S →+* S).comp g = g.comp a.symm := by
    refine RingHom.ext (fun x => ?_)
    change b.symm (g x) = g (a.symm x)
    rw [RingEquiv.symm_apply_eq]
    exact ((DFunLike.congr_fun e (a.symm x)).trans (congrArg g (a.apply_symm_apply x))).symm
  obtain ⟨l, hl⟩ := h.exists_liftSquare _ φ.toLinearMap u e
  obtain ⟨r, hr⟩ := h.exists_liftSquare _ φ.symm.toLinearMap u i
  refine ⟨{ l with
    invFun := r
    left_inv := ?_
    right_inv := ?_ }, hl⟩

  · have : r.comp l = LinearMap.id := h.ext (by simp [hl, hr])
    exact DFunLike.congr_fun this
  · have : l.comp r = LinearMap.id := h.ext (by simp [hl, hr])
    exact DFunLike.congr_fun this

variable {k' U : Type} [Field k'] [CharP k' p] [PerfectRing k' p]
  [AddCommGroup U] [Module (WittVector p k') U]
  {σ : k →+* k'} {u : V →ₛₗ[WittVector.map (p := p) σ] U}

theorem frob (bc : IsBC u) :
    ∃ ψ : U ≃ₛₗ[(WittVector.frobeniusEquiv p k' :
        WittVector p k' →+* WittVector p k')] U,
      (∀ x, ψ (u x) = u (f x)) ∧
      (∀ L, turn ψ (spanMap u L) = spanMap u (turn f L)) := by
  obtain ⟨ψ, e⟩ := lift _ (WittVector.frobeniusEquiv p k') f
    (by
      rw [sigma, sigma]
      have h : (AG.pfrob k' p).comp σ = σ.comp (AG.pfrob k p) :=
        RingHom.ext fun x => (map_pow σ x p).symm
      exact congrArg WittVector.map h)
    bc
  refine ⟨ψ, e, fun L => ?_⟩
  rw [turn, turn, ← spanMap_eq_map, ← spanMap_eq_map]
  exact spanMap_square e L

open scoped Pointwise

theorem lattice (bc : IsBC u) (lat : IsLattice (p : WittVector p k) n L) :
    IsLattice (p : WittVector p k') n (spanMap u L) ∧
    (∀ M, Portrait.step L M → Portrait.step (spanMap u L) (spanMap u M)) ∧
    (∀ M, M ≤ L → spanMap u M ≤ spanMap u L) ∧
    spanMap u ((p : WittVector p k) • L) = (p : WittVector p k') • spanMap u L := by
  have reg : IsRegular (WittVector.map (p := p) σ p) := by
    rw [map_natCast]
    exact wittLink.leg.regular
  have h := lat.spanMap bc reg
  rw [map_natCast] at h
  refine ⟨h, fun M s => ?_, fun _ a => spanMap_mono a,
    by rw [spanMap_smul, map_natCast]⟩
  apply (mod_iff wittLink.leg).mp
  exact ((mod_iff wittLink.leg).mpr s).baseChange (τ := σ) rfl (map_natCast _ _) _
    (lat.isBC_restrict bc reg rfl)

end Extend
end OAI.NumberTheory.Langlands.LatticeModifications.Two.Semi
