module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.Graphs
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSaturation

/-!
# Stripes — column spaces over a PID
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization

open Groups Matrix
open scoped ComplexOrder

open Module

variable {A : Type} [CommRing A] {n : Type} [Fintype n]

/-- A subbundle in a fixed frame, presented as a split
matrix of columns. -/
structure Stripe (A : Type) [CommRing A] (n : Type) [Fintype n] where
  rank : ℕ
  inc : Matrix n (Fin rank) A
  chart : Matrix (Fin rank) n A
  eq : chart * inc = 1

namespace Stripe

instance [Countable A] : Countable (Stripe A n) := by
  have (u v : Type) [Finite u] [Finite v] : Countable (Matrix u v A) :=
    by unfold Matrix; infer_instance
  let f : Stripe A n → Σ r, Matrix n (Fin r) A × Matrix (Fin r) n A :=
    fun S ↦ ⟨S.rank,S.inc,S.chart⟩
  refine Function.Injective.countable (f := f) ?_
  rintro ⟨r,_,_,_⟩ ⟨s,_,_,_⟩ e
  obtain rfl : r = s := congrArg Sigma.fst e
  simp [f] at e
  rcases e with ⟨rfl,rfl⟩
  rfl

variable (S : Stripe A n) (ρ : A →+* ℂ)

def val : Sub n := (S.inc.map ρ).mulVecLin.range

lemma val_twist (σ : GalC) :
    twistSub σ (S.val ρ) = S.val (σ.toRingHom.comp ρ) := by
  rw [val, twistSub_range]
  rfl

lemma val_defined {K : IntermediateField ℚ ℂ} (h : ∀ x, ρ x ∈ K) :
    DefinedOver K (SetLike.coe (S.val ρ)) := by
  rw [definedOver_iff_twistSub]
  intro σ hs
  have e : σ.toRingHom.comp ρ = ρ := RingHom.ext fun x ↦ hs ⟨_,h x⟩
  rw [val_twist, e]

lemma map_eq : S.chart.map ρ * S.inc.map ρ = 1 := by
  rw [← Matrix.map_mul, S.eq, Matrix.map_one _ (map_zero ρ) (map_one ρ)]

lemma dim : finrank ℂ (S.val ρ) = S.rank := by
  rw [val, LinearMap.finrank_range_of_inj, finrank_fintype_fun_eq_card, Fintype.card_fin]
  exact minj_iff_leftInverse.mpr ⟨_,S.map_eq ρ⟩

def proj : Matrix n n A := S.inc * S.chart

lemma mem_val {x} :
    x ∈ S.val ρ ↔ S.proj.map ρ *ᵥ x = x := by
  rw [proj, Matrix.map_mul]
  constructor
  · rintro ⟨y,rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc, map_eq, Matrix.mul_one]
  · exact fun h ↦ ⟨S.chart.map ρ *ᵥ x, by rwa [mulVecLin_apply, mulVec_mulVec]⟩

lemma le_iff (T : Stripe A n) :
    S.val ρ ≤ T.val ρ ↔ (T.proj * S.inc).map ρ = S.inc.map ρ := by
  rw [Matrix.map_mul, ext_iff_mulVec]
  simp_rw [← mulVec_mulVec, ← mem_val]
  exact ⟨fun h _ ↦ h ⟨_,rfl⟩, by rintro h _ ⟨x,rfl⟩; exact h x⟩

lemma specialize (T : Stripe A n) (inj : Function.Injective ρ)
    (h : S.val ρ ≤ T.val ρ) (τ : A →+* ℂ) : S.val τ ≤ T.val τ := by
  rw [le_iff] at h ⊢
  rw [Matrix.map_injective inj h]

section

variable [IsPrincipalIdealRing A] [IsDomain A]

/-- Extend generic subspace to a stripe. -/
lemma extend (L : IntermediateField ℚ ℂ) [Algebra A L] [IsFractionRing A L]
    (ev : (algebraMap L ℂ).comp (algebraMap A L) = ρ)
    {X : Sub n} (h : DefinedOver L (SetLike.coe X)) :
    ∃ S : Stripe A n, S.val ρ = X := by
  classical
  obtain ⟨B,hB,hi,hr⟩ := h.exists_minj_range (Fintype.card_fin _).symm
  have inj : Function.Injective ρ := ev ▸
    (algebraMap L ℂ).injective.comp (IsFractionRing.injective A L)
  obtain ⟨Q,P,C,g,e⟩ :=
    MumfordTate.M.Trellis.splitOverPID ρ inj B (minj_iff_leftInverse.mp hi) (by
      obtain ⟨M,eM⟩ := isRationalPoint_matrix_iff_range.mp hB
      obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A)
        (fun p : n × Fin (finrank ℂ X) ↦ M p.1 p.2)
      choose u hu using hd
      have unit := (IsLocalization.map_units L d).map (algebraMap L ℂ)
      refine ⟨unit.unit, of fun i j ↦ u (i,j), ?_⟩
      rw [← ev, ← eM]
      ext i j
      rw [map_apply, of_apply, RingHom.comp_apply, hu, Algebra.smul_def, map_mul]
      rfl)
  let S : Stripe A n := ⟨_,P,C,g⟩
  refine ⟨S, Submodule.eq_of_le_of_finrank_eq ?_ (S.dim ρ)⟩
  rintro _ ⟨x,rfl⟩
  change P.map ρ *ᵥ x ∈ X
  rw [← e, ← mulVec_mulVec]
  exact hr.le ⟨_,rfl⟩

end

/-! ## Reading off a pairing -/

def HasPoints (A : Type) [CommRing A] : Prop :=
  ∀ I : Ideal A, I ≠ ⊤ → ∃ ρ : A →+* ℂ, I ≤ RingHom.ker ρ

open MatrixApprox

lemma split [DecidableEq n] {m : Type} [Fintype m]
    (P : Matrix n m A) (pts : HasPoints A)
    (sur : ∀ σ : A →+* ℂ, Function.Surjective (P.map σ).mulVec) :
    ∃ Q : Matrix m n A, P * Q = 1 := by
  let I : Ideal A := {
    carrier := {r | ∃ Q : Matrix m n A, P * Q = r • 1}
    zero_mem' := ⟨0, by rw [Matrix.mul_zero, zero_smul]⟩
    add_mem' := by
      rintro _ _ ⟨x,hx⟩ ⟨y,hy⟩
      exact ⟨x+y, by rw [Matrix.mul_add, hx, hy, add_smul]⟩
    smul_mem' := by
      rintro r _ ⟨x,hx⟩
      exact ⟨r • x, by rw [Matrix.mul_smul, hx, smul_eq_mul, mul_smul]⟩
  }
  by_cases one : 1 ∈ I
  · obtain ⟨Q,hQ⟩ := one
    exact ⟨Q, by rw [hQ, one_smul]⟩
  obtain ⟨σ,hσ⟩ := pts I (fun h ↦ one (h.symm ▸ Submodule.mem_top))
  obtain ⟨f,hf⟩ := minj_exists_rows_unit (minj_transpose.mpr (sur σ))
  let M := P.submatrix id f
  have mm : M.det ∈ I :=
    ⟨basisMap A f * M.adjugate, by rw [← Matrix.mul_assoc, mul_basisMap, mul_adjugate]⟩
  change IsUnit (σ.mapMatrix M)ᵀ at hf
  rw [isUnit_iff_isUnit_det, det_transpose, ← RingHom.map_det] at hf
  exact (hf.ne_zero (hσ mm)).elim

lemma bundle_form [DecidableEq n]
    (G : Stripe A (n ⊕ n)) (pts : HasPoints A)
    (pr : ∀ σ : A →+* ℂ, view (G.val σ) = S.val σ) :
    ∃ B : Matrix n n A, ∀ σ : A →+* ℂ, Shows (G.val σ) (B.map σ) := by
  let f : Matrix n (n ⊕ n) A := fromCols 1 0
  let g : Matrix n (n ⊕ n) A := fromCols 0 1
  let P := S.chart * (f * G.inc)
  have pe (σ : A →+* ℂ) :
      P.map σ = S.chart.map σ * (front n * G.inc.map σ) := by
    unfold P f
    rw [Matrix.map_mul, Matrix.map_mul, fromCols_map, Matrix.map_one _ (map_zero σ) (map_one σ),
      Matrix.map_zero _ (map_zero σ)]
    rfl
  obtain ⟨Q,hQ⟩ := split P pts (by
    intro σ y
    obtain ⟨x,⟨z,rfl⟩,e⟩ := (pr σ).ge (show S.inc.map σ *ᵥ y ∈ _ from ⟨_, rfl⟩)
    rw [mulVecLin_apply, mulVecLin_apply] at e
    exact ⟨z, by rw [pe, ← mulVec_mulVec, ← mulVec_mulVec, e, mulVec_mulVec, map_eq, one_mulVec]⟩)
  refine ⟨g * (G.inc * (Q * S.chart)), ?_⟩
  intro σ
  have gm : g.map σ = rear n := by
    rw [rear, show g = _ from rfl, fromCols_map, Matrix.map_one _ (map_zero σ) (map_one σ),
      Matrix.map_zero _ (map_zero σ)]
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, gm]
  refine shows_rear _ (fun x hx ↦ ?_)
  rw [pr] at hx
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine ⟨⟨_,rfl⟩, ?_⟩
  have hv (y) : front n *ᵥ (G.inc.map σ *ᵥ y) ∈ S.val σ := (pr σ).le ⟨_,⟨_,rfl⟩,rfl⟩
  rw [← (S.mem_val σ).mp (hv _), proj, Matrix.map_mul, ← mulVec_mulVec,
    mulVec_mulVec (M := front n), mulVec_mulVec (M := S.chart.map σ), ← pe,
    mulVec_mulVec (M := P.map σ), ← Matrix.map_mul, hQ, Matrix.map_one _ (map_zero σ) (map_one σ),
    one_mulVec, mulVec_mulVec, ← Matrix.map_mul]
  exact (S.mem_val σ).mp hx

end Stripe

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization
