module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Pannier

/-! Packaging the lower/upper race. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Ordinary

open Filter Capsule

section
variable {X : Type*} [Lattice X] [Ranked X]
  {Y : Type*} {f : Y → X} {s : Set Y}
  {p d B v : ℝ}

lemma pass_image {x : X} : Pass (f '' s) v x ↔ ∀ y ∈ s, gap (f y) x ≤ v :=
  Set.forall_mem_image

variable [OrderBot X]

def Wins (p d B v : ℝ) (t : Set X) : Prop :=
  ∃ (N : ℕ) (R : Fin N → X), (∀ j, R j ∈ t) ∧ N * p ≤ B * d ∧
    v * d ≤ rk (Finset.univ.sup R)

lemma wins_image :
    Wins p d B v (f '' s) ↔
      ∃ b : Pannier Y, b.Good p d B s ∧ v*d ≤ rk (b.join f) := by
  constructor
  · rintro ⟨n,x,h,l,r⟩
    choose y hy e using h
    refine ⟨⟨n,y⟩,⟨hy,l⟩,?_⟩
    rw [← show (fun i => f (y i)) = x from funext e] at r
    exact r
  · rintro ⟨b,⟨h,l⟩,r⟩
    exact ⟨_,_,fun j => ⟨_,h j,rfl⟩,l,r⟩

lemma Wins.mono {B' v'} {t : Set X} (h : Wins p d B v t)
    (hd : 0 ≤ d) (hb : B ≤ B') (hv : v' ≤ v) : Wins p d B' v' t := by
  obtain ⟨n,x,h,l,r⟩ := h
  exact ⟨n,x,h,l.trans (mul_le_mul_of_nonneg_right hb hd),
    (mul_le_mul_of_nonneg_right hv hd).trans r⟩

end

variable {I : Type*} {U : UFrame I} {X : I → Type*}
  [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, OrderBot (X i)]
  {p d : I → ℝ} {v : ℝ} {t : ∀ i, ℕ → Set (X i)}

lemma lower_iff_wins :
    Lower U p d v t ↔ ∀ ε > 0, ∃ n, ∃ B > 0, ∀ᶠ i in U.f,
      Wins (p i) (d i) B (v-ε) (t i n) := Iff.rfl

lemma upper_iff_wins (hd : ∀ᶠ i in U.f, 0 < d i) :
    Upper U p d v t ↔ ∀ n, ∀ B > 0, ∀ ε > 0, ∀ᶠ i in U.f,
      ¬ Wins (p i) (d i) B (v+ε) (t i n) := by
  constructor
  · intro h n B hB ε he
    filter_upwards [hd,h n B hB _ (half_pos he)] with i di h
    rintro ⟨N,x,hx,l,r⟩
    have := (le_of_mul_le_mul_right (r.trans (h N x hx l)) di)
    linarith only [he,this]
  · intro h n B hB ε he
    filter_upwards [h n B hB ε he] with i hi N x hx l
    exact le_of_not_ge (fun r => hi ⟨N,x,hx,l,r⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Ordinary
