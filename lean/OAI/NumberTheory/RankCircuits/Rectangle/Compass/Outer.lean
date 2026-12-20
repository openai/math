module
public import OAI.NumberTheory.RankCircuits.Rectangle.Compass.Signal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

namespace Cabin
variable {P} (X : Cabin P)

variable {ι α : Type} [Fintype ι]

open Classical SignalLab

variable (f : α → Gal(K/ℚ) → K) (l : ι → α) (k : ι → ℤ)

def outer : Matrix ι ι P.F :=
  Matrix.diagonal (fun i => P.ι ((liftUnit P X.j (f (l i)))⁻¹ ^ k i : P.Tˣ))

def whirl (σ : Gal(K/ℚ)) : Matrix ι ι K := Matrix.diagonal (fun i => f (l i) σ ^ k i)

def trimNib := penNib (X.outer f l k)

lemma trim_cancel :
    (X.trimNib f l k).comp (X.trimNib f l (-k)) = .id := by
  have e : X.outer f l k * X.outer f l (-k) = 1 := by
    rw [outer,outer,Matrix.diagonal_mul_diagonal]
    ext i j; obtain rfl|ne := eq_or_ne i j
    · rw [Matrix.diagonal_apply_eq,← map_mul,← Units.val_mul,Pi.neg_apply,zpow_neg,
        mul_inv_cancel]; simp
    · simp [ne]
  rw [trimNib,trimNib,← penNib_mul,e,penNib_one]

lemma trim_preserves (L : P.Lattice) :
    lanes ι L ≤ (lanes ι L).comap (X.trimNib f l k) := by
  rw [trimNib,penNib_le]
  intro i j
  obtain rfl|ne := eq_or_ne i j
  · rw [outer,Matrix.diagonal_apply_eq]
    exact scale_ι ..
  · rw [outer,Matrix.diagonal_apply_ne _ ne,← map_zero P.ι]; exact scale_ι ..

variable {f}
variable (u : ∀ a, TensorUnit p (f a))

omit [Fintype ι] in
include u in
lemma whirl_ok (σ : Gal(K/ℚ)) (i j) (v : FinEmb K p) :
    ‖v (σ (whirl f l k σ i j))‖ ≤ 1 := by
  unfold whirl

  obtain rfl|ne := eq_or_ne i j
  · have h : ‖v (σ (f (l i) σ))‖ = 1 := (u (l i)).2 σ (PrismRaw.changeColor v σ)
    rw [Matrix.diagonal_apply_eq,map_zpow₀,map_zpow₀,norm_zpow,h,one_zpow]
  · simp [ne]

include u
variable [PrismAPI]

lemma outer_ratio (σ : Gal(K/ℚ)) :
    ∃ ξ : α → P.Fˣ,
      (∀ a, P.ι (P.β (X.j,σ)) ∣ (ξ a : P.F) - 1) ∧
      X.outer f l k * P.float (whirl f l k σ) =
        Matrix.diagonal (fun i => ((ξ (l i)^k i : P.Fˣ) : P.F)) := by
  have fu (a) : IsUnit (f a σ) := by
    rw [isUnit_iff_ne_zero]; intro h
    have := (u a).2 σ v; simp [h] at this
  let g a := liftUnit P X.j (f a)
  let ξ a := (Units.map P.ι.toMonoidHom ((g a)⁻¹)) *
    Units.map P.κ.toMonoidHom (fu a).unit
  refine ⟨ξ, fun a => P.atX_eq.mp ?_,?_⟩
  · change P.atX _ (P.ι ↑((g a)⁻¹) * P.κ (f a σ)) = _
    have e := lift_at P X.j (u a) σ
    rw [map_mul,← e,← map_mul,← map_mul,← Units.val_mul]

    simp [g]
  · ext i j; rw [outer,Matrix.diagonal_mul,whirl,float,Matrix.map_apply]
    obtain rfl|ne := eq_or_ne i j
    · rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
      unfold ξ
      rw [mul_zpow,← map_zpow,← map_zpow,Units.val_mul]
      congr 1
      change _ = P.κ (↑((fu _).unit ^ k i))
      simp
    · simp [ne]
end Cabin
end OAI.NumberTheory.RankCircuits.Square
