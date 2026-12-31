module

public import OAI.NumberTheory.Langlands.RankHom

/-!
# Independent pairs of registers

Used for external tensor products of flags.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- A tensoring of independent ranked lattices into a joint lattice. -/
@[ext] structure IndepPair (L M N : Type*)
    [Lattice L] [BoundedOrder L] [Ranked L]
    [Lattice M] [BoundedOrder M] [Ranked M]
    [Lattice N] [BoundedOrder N] [Ranked N] where
  left : BoundedLatticeHom L N
  right : BoundedLatticeHom M N
  rk_inf (x y) : rk (left x ⊓ right y) = rk x * rk y

namespace IndepPair

variable {L M N : Type*}

section
variable [Lattice L] [BoundedOrder L] [Ranked L]
  [Lattice M] [BoundedOrder M] [Ranked M]
  [Lattice N] [BoundedOrder N] [Ranked N]
  (P : IndepPair L M N)

/-- The external product cut. -/
def rect (x : L) (y : M) : N := P.left x ⊓ P.right y

@[simp] theorem rk_rect (x y) : rk (P.rect x y) = rk x * rk y :=
  P.rk_inf x y

@[simp] theorem rect_top (x) : P.rect x ⊤ = P.left x := by simp [rect]
@[simp] theorem top_rect (y) : P.rect ⊤ y = P.right y := by simp [rect]

@[simp] theorem rect_bot (x) : P.rect x ⊥ = ⊥ := by simp [rect]
@[simp] theorem bot_rect (y) : P.rect ⊥ y = ⊥ := by simp [rect]

@[simp] theorem rk_left (x) : rk (P.left x) = rk x * rk (⊤ : M) := by
  simpa only [rect_top] using P.rk_rect x ⊤

@[simp] theorem rk_right (y) : rk (P.right y) = rk (⊤ : L) * rk y := by
  simpa only [top_rect] using P.rk_rect ⊤ y

include P in
theorem rk_top : rk (⊤ : N) = rk (⊤ : L) * rk (⊤ : M) := by
  simpa only [map_top] using P.rk_left ⊤

theorem rect_inf_rect (x x' y y') :
    P.rect x y ⊓ P.rect x' y' = P.rect (x ⊓ x') (y ⊓ y') := by
  rw [rect, rect, rect, map_inf, map_inf, inf_inf_inf_comm]

theorem rect_mono {x x' y y'} (hx : x ≤ x') (hy : y ≤ y') :
    P.rect x y ≤ P.rect x' y' :=
  inf_le_inf (OrderHomClass.monotone _ hx) (OrderHomClass.monotone _ hy)

@[simp] theorem rect_sup (x y y') : P.rect x (y ⊔ y') = P.rect x y ⊔ P.rect x y' := by
  symm
  refine eq_of_le_of_rk_ge (sup_le (P.rect_mono le_rfl le_sup_left)
    (P.rect_mono le_rfl le_sup_right)) ?_
  have h := rk_sup_add_rk_inf (P.rect x y) (P.rect x y')
  rw [rect_inf_rect, inf_idem, rk_rect, rk_rect, rk_rect, ← mul_add,
      ← rk_sup_add_rk_inf y y', mul_add, add_left_inj] at h
  rw [h, rk_rect]

/-- Swap. -/
def swap : IndepPair M L N where
  left := P.right
  right := P.left
  rk_inf x y := by rw [inf_comm, P.rk_inf, mul_comm]

theorem swap_rect (x y) : P.swap.rect x y = P.rect y x :=
  inf_comm _ _

@[simp] theorem sup_rect (x x' y) : P.rect (x ⊔ x') y = P.rect x y ⊔ P.rect x' y := by
  simpa only [swap_rect] using P.swap.rect_sup y x x'

/-- Left cylinder. -/
def leftHom' (h : 0 ≤ rk (⊤ : M)) : RankHom L N where
  toBoundedLatticeHom := P.left
  scale := rk (⊤ : M)
  scale_nonneg := h
  rk_apply' x := (P.rk_left x).trans (mul_comm _ _)

/-- Right cylinder. -/
def rightHom' (h : 0 ≤ rk (⊤ : L)) : RankHom M N where
  toBoundedLatticeHom := P.right
  scale := rk (⊤ : L)
  scale_nonneg := h
  rk_apply' x := P.rk_right x

@[simp] theorem leftHom'_apply (h x) : P.leftHom' h x = P.left x := rfl
@[simp] theorem rightHom'_apply (h y) : P.rightHom' h y = P.right y := rfl
@[simp] theorem leftHom'_scale (h) : (P.leftHom' h).scale = rk (⊤ : M) := rfl
@[simp] theorem rightHom'_scale (h) : (P.rightHom' h).scale = rk (⊤ : L) := rfl

end

variable [CompleteLattice L] [Ranked L]
  [CompleteLattice M] [Ranked M]
  [CompleteLattice N] [Ranked N]
  (P : IndepPair L M N)

/-- Left cylinder. -/
def leftHom [CutOK M] : RankHom L N := P.leftHom' (rk_nonneg _)

/-- Right cylinder. -/
def rightHom [CutOK L] : RankHom M N := P.rightHom' (rk_nonneg _)

@[simp] theorem leftHom_apply [CutOK M] (x) : P.leftHom x = P.left x := rfl
@[simp] theorem rightHom_apply [CutOK L] (y) : P.rightHom y = P.right y := rfl
@[simp] theorem leftHom_scale [CutOK M] : P.leftHom.scale = rk (⊤ : M) := rfl
@[simp] theorem rightHom_scale [CutOK L] : P.rightHom.scale = rk (⊤ : L) := rfl

end IndepPair

end OAI.NumberTheory.Langlands
