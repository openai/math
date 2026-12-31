module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model.Calibration.Plays

/-!
# Winding on the packet matrices

One reading is already linear in the registry matrix; the other
becomes linear after a left multiplication by the wire matrix.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source

open Filter Real

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Model

variable (m : Model ℓ)

open scoped _root_.Matrix

section
variable {A R : Type} [AddCommGroup A] [CommRing R] {n : ℕ}

abbrev Cells (n : ℕ) (R : Type) := Fin n × Fin n → R

def flat : Mat n R ≃ₗ[R] Cells n R where
  toFun x i := x i.1 i.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := Matrix.of (fun i j ↦ y (i, j))
  left_inv _ := rfl
  right_inv _ := rfl

variable (f : A →+ Mat n R) (s : A →+ R) (r : R)

def lowRead : A →+ (Cells n R × R →+ R) where
  toFun a := {
    toFun := fun w ↦ (r • flat (f a)ᵀ) ⬝ᵥ w.1 + s a * w.2
    map_zero' := by simp
    map_add' := by intros; simp [dotProduct_add, mul_add]; abel
  }
  map_zero' := by ext; simp
  map_add' _ _ := by
    ext
    simp [smul_add, add_dotProduct, add_mul]
    abel

def highRead : A →+ (Cells n R × R →+ Cells n R) where
  toFun a := {
    toFun := fun w ↦ flat (f a * flat.symm w.1 - (s a * w.2 * r) • 1)
    map_zero' := by simp
    map_add' := by intros; simp [mul_add, add_mul, add_smul]; abel
  }
  map_zero' := by ext; simp
  map_add' _ _ := by
    apply AddMonoidHom.ext; intro
    simp [add_mul, add_smul]
    abel

def move (g : G →* Mat n R) (x : G) : Cells n R ≃ Cells n R where
  toFun y := flat (g x * flat.symm y)
  invFun y := flat (g x⁻¹ * flat.symm y)
  left_inv y := by dsimp only; rw [flat.symm_apply_apply, ← mul_assoc, ← map_mul,
    inv_mul_cancel, map_one, one_mul, flat.apply_symm_apply]
  right_inv y := by dsimp only; rw [flat.symm_apply_apply, ← mul_assoc, ← map_mul,
    mul_inv_cancel, map_one, one_mul, flat.apply_symm_apply]

lemma highRead_eq (g : G →* Mat n R) {a x} (h : f a = g x) (u : s a = 1) (w) :
    highRead f s r a w =
      move g x (w.1 - w.2 • r • flat (g x⁻¹)) := by
  change flat (f a * _ - (s a * w.2 * r) • 1) = flat (g x * _)
  congr 1
  rw [h, u, one_mul, smul_smul, map_sub, map_smul, flat.symm_apply_apply,
    mul_sub, mul_smul_comm, ← map_mul, mul_inv_cancel, map_one]

end

private lemma transfer {A B : Type} {a b : A → B}
    (hb : Function.Surjective b) (e : B ≃ B) (h : ∀ w, a w = e (b w)) :
    Function.Surjective a ∧ Function.Surjective b ∧ ∀ w w', a w = a w' ↔ b w = b w' := by
  rw [show a = e ∘ b from funext h]
  exact ⟨e.surjective.comp hb, hb, fun _ _ ↦ e.injective.eq_iff⟩

namespace Calibration

open ArithmeticGeometry.Langlands

variable {m} (c : m.Calibration) (M : ℕ) (x : ℝ)

lemma low : c.packet.Admits m.rep (c.packet.reveal M x) := by
  obtain ⟨f, s, h⟩ := m.expands (Packet.k M)
  let r := m.red M ((c.scale M).amp .low x)
  refine ⟨lowRead f s r, fun g ↦ transfer ?_ (Equiv.refl _) (fun w ↦ ?_)⟩
  · exact fun y ↦ ⟨(0, y), by simp [Packet.reveal]⟩
  change Cells m.n (m.W M) × m.W M at w
  change (r • flat (f (m.rep.red _ g))ᵀ) ⬝ᵥ w.1 + s (m.rep.red _ g) * w.2 =
    (r • flat (m.label M (((m.F M).proj g)⁻¹)⁻¹)ᵀ) ⬝ᵥ w.1 + w.2
  rw [(h g).1, (h g).2, one_mul, inv_inv, label_proj]
  rfl

lemma high : c.packet.Admits m.rep (c.packet.complement M x) := by
  obtain ⟨f, s, h⟩ := m.expands (Packet.k M)
  let r := m.red M ((c.scale M).amp .high x)
  refine ⟨highRead f s r, fun g ↦ transfer ?_ (move (m.mat M) g) (fun w ↦ ?_)⟩
  · exact fun y ↦ ⟨(y, 0), by simp [Packet.complement]⟩
  change Cells m.n (m.W M) × m.W M at w
  change highRead f s r (m.rep.red _ g) w = move (m.mat M) g
    (w.1 - w.2 • r • flat (m.label M (((m.F M).proj g)⁻¹)))
  rw [← map_inv, label_proj]
  exact highRead_eq _ _ _ _ (h g).1 (h g).2 _

def registry [PeriodRings] [RedBounds] (hm : m.Valid) : c.packet.Registry where
  ix := Fin m.k
  ℓ := ℓ
  res := m.τ.resChar_eq
  rep := m.rep
  geometric := hm.geo
  effective := hm.eff
  disc := m.level_disc hm
  degree := m.level_degree
  unram := m.level_unram
  frob M v h := proj_frob _ v (m.level_unram M v h)
  carries := m.carries
  reveal := c.low
  complement := c.high

end Calibration

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model
