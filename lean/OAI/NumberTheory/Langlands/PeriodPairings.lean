module

public import OAI.NumberTheory.Langlands.PeriodDuality
public import OAI.NumberTheory.Langlands.FRep.PeriodBasic

/-!
# Pairings on period tensors
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

open Module Function

namespace PT

variable {k A X Y : Type} [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [FiniteDimensional k Y] (b : X →ₗ[k] Y →ₗ[k] k)

/-- Scalar extension of a pairing. -/
def pair : PT k k X A →ₗ[k] PT k k Y A →ₗ[k] A where
  toFun x := (Algebra.TensorProduct.lid k A).toLinearMap ∘ₗ
    (dual (map b LinearMap.id x)).restrictScalars k
  map_add' := by
    intro x y
    rw [map_add, map_add]
    exact LinearMap.ext fun z => map_add (Algebra.TensorProduct.lid k A) _ _
  map_smul' := by
    intro c x
    rw [map_smul, show dual (c • map b (LinearMap.id (M := A)) x) =
      c • dual (map b LinearMap.id x) from map_smul (dual.restrictScalars k) _ _]
    exact LinearMap.ext fun z => map_smul (Algebra.TensorProduct.lid k A) _ _

theorem pair_apply (x : PT k k X A) (y : PT k k Y A) :
    pair b x y = (Algebra.TensorProduct.lid k A) (dual (map b LinearMap.id x) y) := rfl

theorem pair_tmul (x : X) (y : Y) (a c : A) :
    pair b (tmul k k x a) (tmul k k y c) = b x y • (a * c) := by
  rw [pair_apply, map_tmul, dual_tmul]; rfl

theorem pair_injective (hb : Injective b) : Injective (pair (A := A) b) :=
  fun _ _ e => map_injective hb (g := LinearMap.id) injective_id
    (dual.injective (LinearMap.ext fun y => (Algebra.TensorProduct.lid k A).injective
      (LinearMap.congr_fun e y)))

theorem pair_rmul (x : PT k k X A) (a : A) (y : PT k k Y A) :
    pair b x (rmul k k Y a y) = a * pair b x y := by
  rw [pair_apply, ← one_tmul_smul, map_smul, smul_eq_mul, map_mul,
    Algebra.TensorProduct.lid_tmul, one_smul, ← pair_apply]

theorem pair_flip [FiniteDimensional k X] (x : PT k k X A) (y : PT k k Y A) :
    pair b.flip y x = pair b x y := by
  induction x using induction_on with
  | zero => simp
  | add _ _ ih ih' => rw [map_add, ih, ih', map_add, LinearMap.add_apply]
  | tmul x a =>
    induction y using induction_on with
    | zero => simp
    | add _ _ ih ih' => rw [map_add, LinearMap.add_apply, ih, ih', map_add]
    | tmul y c => rw [pair_tmul, pair_tmul, mul_comm]; rfl

end PT

namespace CyclotomicDuality

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {i : G →* Gp p}
    {X Y : FRep ℚ_[p] G} {b : X →ₗ[ℚ_[p]] Y →ₗ[ℚ_[p]] ℚ_[p]}

local notation "k" => ℚ_[p]

theorem flip (h : CyclotomicDuality i b) : CyclotomicDuality i b.flip :=
  ⟨h.right, h.left, fun g y x => h.multiplier g x y⟩

theorem comp {H : Type} [Group H] (h : CyclotomicDuality i b) (j : H →* G) :
    CyclotomicDuality (X := X.comp j) (Y := Y.comp j) (i.comp j) b :=
  ⟨h.left, h.right, fun g => h.multiplier (j g)⟩

variable {A : Type} [CommRing A] [Algebra ℚ_[p] A]
    {σ : Representation ℚ_[p] G A} {t : A}

theorem pair_diag (h : CyclotomicDuality i b) (hσ : PeriodAction σ)
    (ht : ∀ g, σ g t = cycloQ _ p (i g) • t) (g : G)
    (x : PT k k X A) (y : PT k k Y A) :
    t * PT.pair b (X.diag σ g x) (Y.diag σ g y) = σ g (t * PT.pair b x y) := by
  induction x using PT.induction_on with
  | zero => simp
  | add _ _ ih ih' =>
    rw [map_add, map_add, LinearMap.add_apply, mul_add, ih, ih',
      map_add, LinearMap.add_apply, mul_add, map_add]
  | tmul x a =>
    induction y using PT.induction_on with
    | zero => simp
    | add _ _ ih ih' =>
      rw [map_add, map_add, mul_add, ih, ih', map_add, mul_add, map_add]
    | tmul y c =>
      rw [FRep.diag_tmul, FRep.diag_tmul, PT.pair_tmul, PT.pair_tmul, hσ.mul, map_smul, hσ.mul,
        h.multiplier, ht, mul_smul, mul_smul_comm, smul_mul_assoc]

theorem exists_pair_ne (h : CyclotomicDuality i b) (hy : Y.Admissible σ)
    {x : PT k k X A} (hx : x ≠ 0) : ∃ y ∈ Y.periods σ, PT.pair b x y ≠ 0 := by
  by_contra! hh
  refine hx (PT.pair_injective b h.left.1 (LinearMap.ext fun y => ?_))
  rw [map_zero, LinearMap.zero_apply]
  induction y using hy.induction with
  | add _ _ ih ih' => rw [map_add, ih, ih', add_zero]
  | period _ y hym => rw [PT.pair_rmul, hh y hym, mul_zero]

variable {K : Type} [Field K] [Algebra ℚ_[p] K] {ι : K →ₐ[ℚ_[p]] A}

theorem pair_const (h : CyclotomicDuality i b) (hr : RegularAction σ ι)
    (ht : ∀ g, σ g t = cycloQ _ p (i g) • t)
    {x : PT k k X A} (hx : x ∈ X.periods σ) {y : PT k k Y A} (hy : y ∈ Y.periods σ) :
    t * PT.pair b x y ∈ ι.range :=
  hr.const fun g => by rw [← h.pair_diag hr.toPeriodAction ht, hx g, hy g]

theorem exists_pair_one (h : CyclotomicDuality i b) (hr : RegularAction σ ι)
    (hu : IsUnit t) (ht : ∀ g, σ g t = cycloQ _ p (i g) • t)
    (hy : Y.Admissible σ) {x : PT k k X A} (hx : x ∈ X.periods σ) (hne : x ≠ 0) :
    ∃ y ∈ Y.periods σ, t * PT.pair b x y = 1 := by
  obtain ⟨y, hym, hne'⟩ := h.exists_pair_ne hy hne
  obtain ⟨c, hc⟩ := h.pair_const hr ht hx hym
  change ι c = _ at hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, ← mul_zero t] at hc
    exact hne' (hu.mul_right_inj.mp hc.symm)
  refine ⟨PT.rmul k k Y (ι c⁻¹) y, fun g => ?_, ?_⟩
  · rw [hr.diag_rmul, hr.fixed, hym g]
  · rw [PT.pair_rmul, mul_left_comm, ← hc, ← map_mul, inv_mul_cancel₀ hc0, map_one]

end CyclotomicDuality

namespace FRep

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {G : Type} [Group G] {X Y : FRep k G} (σ : Representation k G A)

/-- Scalar-valued pairing on periods via a functional. -/
def periodsPair (b : X →ₗ[k] Y →ₗ[k] k) (t : A) (L : A →ₗ[k] k) :
    X.periods σ →ₗ[k] Y.periods σ →ₗ[k] k :=
  ((PT.pair b).compr₂ (L ∘ₗ LinearMap.mulLeft k t)).compl₁₂
    (X.periods σ).subtype (Y.periods σ).subtype

theorem periodsPair_apply (b : X →ₗ[k] Y →ₗ[k] k) (t : A) (L : A →ₗ[k] k)
    (x : X.periods σ) (y : Y.periods σ) :
    periodsPair σ b t L x y = L (t * PT.pair b x y) := rfl

theorem periodsPair_flip (b : X →ₗ[k] Y →ₗ[k] k) (t : A) (L : A →ₗ[k] k) :
    periodsPair σ b.flip t L = (periodsPair σ b t L).flip := by
  refine LinearMap.ext fun y => LinearMap.ext fun x => ?_
  rw [LinearMap.flip_apply, periodsPair_apply, periodsPair_apply, PT.pair_flip]

end FRep

namespace FRep

variable {k E A G : Type} [Field k] [Field E] [Algebra k E] [CommRing A] [Algebra k A]
    [Group G] {X Y : FRep E G} {σ : Representation k G A}

theorem Admissible.of_tensor_equiv (hy : Y.Admissible σ)
    (f : PT k E X A →ₗ[E] PT k E Y A) (hf : Bijective f)
    (he : ∀ g x, f (X.diag σ g x) = Y.diag σ g (f x))
    (hm : ∀ a x, f (PT.rmul k E X a x) = PT.rmul k E Y a (f x)) :
    X.Admissible σ := by
  have ht : ∀ y, y ∈ ((X.periodSpan σ).restrictScalars E).map f := by
    intro y
    induction y using hy.induction with
    | add _ _ ih ih' => exact Submodule.add_mem _ ih ih'
    | period a y hy' =>
      obtain ⟨x, rfl⟩ := hf.2 y
      have hx : x ∈ X.periods σ := fun g => hf.1 ((he g x).trans (hy' g))
      rw [← hm]
      exact ⟨_, periodSpan_rmul a (mem_periodSpan hx), rfl⟩
  refine admissible_iff.mpr fun x => ?_
  obtain ⟨z, hz, eq⟩ := ht (f x)
  exact hf.1 eq ▸ hz

end FRep

namespace CyclotomicDuality

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {i : G →* Gp p}
    {X Y : FRep ℚ_[p] G} {b : X →ₗ[ℚ_[p]] Y →ₗ[ℚ_[p]] ℚ_[p]}
    {A : Type} [CommRing A] [Algebra ℚ_[p] A] {σ : Representation ℚ_[p] G A} {t : A}

local notation "k" => ℚ_[p]

theorem admissible (h : CyclotomicDuality i b) (hσ : PeriodAction σ) (hu : IsUnit t)
    (ht : ∀ g, σ g t = cycloQ _ p (i g) • t)
    (hy : Y.dual.Admissible σ) : X.Admissible σ := by
  let B : X →ₗ[k] Y.dual := b
  refine hy.of_tensor_equiv (PT.map B (LinearMap.mulLeft k t))
    (PT.map_bijective h.left (IsUnit.isUnit_iff_mulLeft_bijective.mp hu)) ?_ ?_
  · intro g x
    induction x using PT.induction_on with
    | zero => simp
    | add _ _ ih ih' => rw [map_add, map_add, ih, ih', map_add, map_add]
    | tmul x a =>
      have hb : B (X.ρ g x) = cycloQ _ p (i g) • Y.dual.ρ g (B x) := by
        refine LinearMap.ext fun y => ?_
        change b (X.ρ g x) y = _ * b x (Y.ρ g⁻¹ y)
        rw [← h.multiplier, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl
      rw [FRep.diag_tmul, PT.map_tmul, PT.map_tmul, FRep.diag_tmul, hb,
        LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, hσ.mul, ht, smul_mul_assoc,
        map_smul, LinearMap.smul_apply, map_smul]
  · intro a x
    induction x using PT.induction_on with
    | zero => simp
    | add _ _ ih ih' => rw [map_add, map_add, ih, ih', map_add, map_add]
    | tmul x c =>
      rw [PT.rmul_tmul, PT.map_tmul, PT.map_tmul, PT.rmul_tmul,
        LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, mul_left_comm]

end CyclotomicDuality
end OAI.NumberTheory.Langlands
