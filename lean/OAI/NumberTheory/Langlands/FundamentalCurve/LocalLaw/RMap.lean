module

public import OAI.NumberTheory.Langlands.RankedBasic

/-!
# Endomorphisms preserving cuts

Image and inverse image for an endomorphism of an object of finite
length, on a lattice of invariant subobjects. Here we use an abstract
interface: just a version of adjunction on directed gaps is enough.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

/-- Image/inverse-image pair, adjoint in directed gaps. -/
structure RMap (L : Type*) [Lattice L] [Ranked L] where
  img : L → L
  pre : L → L
  img_le (x) : img x ≤ x
  gap_img (x y) : gap (img x) y = gap x (pre y)

namespace RMap

variable {L : Type*} [Lattice L] [Ranked L] (F G : RMap L)

theorem gc : GaloisConnection F.img F.pre := by
  intro x y
  rw [← gap_eq_zero, F.gap_img, gap_eq_zero]

theorem img_mono : Monotone F.img := F.gc.monotone_l
theorem pre_mono : Monotone F.pre := F.gc.monotone_u
theorem le_pre (x) : x ≤ F.pre x := (F.gc x x).mp (F.img_le x)

@[ext] theorem ext (h : ∀ x, F.img x = G.img x) : F = G := by
  have k : F.pre = G.pre := by
    funext x
    exact eq_of_forall_le_iff (fun y => by rw [← F.gc, h, G.gc])
  have h' := funext h
  cases F; cases G; cases h'; cases k; rfl

@[simp] theorem img_sup (x y) : F.img (x ⊔ y) = F.img x ⊔ F.img y := F.gc.l_sup
@[simp] theorem pre_inf (x y) : F.pre (x ⊓ y) = F.pre x ⊓ F.pre y := F.gc.u_inf

variable (L) in
instance : One (RMap L) := ⟨⟨id, id, fun _ => le_rfl, fun _ _ => rfl⟩⟩

@[simp] theorem one_img (x : L) : (1 : RMap L).img x = x := rfl
@[simp] theorem one_pre (x : L) : (1 : RMap L).pre x = x := rfl

instance : Mul (RMap L) where
  mul F G := {
    img x := F.img (G.img x)
    pre x := G.pre (F.pre x)
    img_le x := (F.img_le _).trans (G.img_le x)
    gap_img x y := by rw [F.gap_img, G.gap_img] }

@[simp] theorem mul_img (x : L) : (F * G).img x = F.img (G.img x) := rfl
@[simp] theorem mul_pre (x : L) : (F * G).pre x = G.pre (F.pre x) := rfl

instance : Monoid (RMap L) where
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl

theorem gap_img_le (x y) : gap (F.img x) (F.img y) ≤ gap x y := by
  rw [F.gap_img]
  exact gap_anti_right ((F.gc _ _).mp le_rfl) x

theorem gap_pre_le (x y) : gap (F.pre x) (F.pre y) ≤ gap x y := by
  rw [← F.gap_img]
  exact gap_mono_left ((F.gc _ _).mpr le_rfl) y

end RMap
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
