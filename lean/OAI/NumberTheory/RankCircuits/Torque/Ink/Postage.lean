/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ink.Calm

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
set_option synthInstance.maxSize 4096


variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V W : C.Obj}
variable (f : V ⟶ₕ V) (g : W ⟶ₕ W)

namespace HX.Obj.Flag

lemma leak_prod_le (X X' : V.Flag) (Y Y' : W.Flag) :
    (X.prod Y).leak (f.prod g) (X'.prod Y') ≤ X.leak f X' + Y.leak g Y' := by
  layer t
  rw [cut_prod,cut_prod, ←Sub.leak_prod]
  apply Sub.leak_mono_left
  rw [Hom.image_le]
  intro _ w hw
  simp [Hom.mem_image] at hw ⊢
  exact ⟨⟨_,hw.1,rfl⟩, ⟨_,hw.2,rfl⟩⟩

lemma leak_right (Z Z' : (V ×ₕ W).Flag) :
    Z.right.leak g Z'.right ≤ Z.leak (f.prod g) Z' := by
  have e : g.comp (Hom.snd V W) = (Hom.snd V W).comp (f.prod g) := by ext; simp
  layer t
  rw [cut_right,cut_right, ←Hom.image_comp,e, Hom.image_comp]
  exact Hom.leak_image_le ..

lemma leak_move_square (X X' : V.Flag) (u : V ≃ₕ W)
    (comm : g.comp u.hom = u.hom.comp f) :
    (u.move X).leak g (u.move X') = X.leak f X' := by
  layer t
  rw [Iso.cut_move,Iso.cut_move, ←Hom.image_comp,comm,Hom.image_comp,u.leak_image]


end HX.Obj.Flag

namespace Assembly.Exchange

variable (X X' : V.Flag) (Y Y' : W.Flag) (Z : (V ×ₕ W).Flag) {k : ℝˢ} {m : G.Mod k}

lemma leak_snd (z : Z.leak (f.prod g) Z = 0) :
    (snd X Y Z k m).leak g (snd X' Y' Z k m) ≤ X.leak f X' + Y.leak g Y' := by
  apply le_trans (Flag.leak_right f g (pair X Y Z k m) (pair X' Y' Z k m))
  unfold pair
  refine (Flag.leak_add_add ..).trans ?_
  rw [Flag.leak_scale, z, mul_zero, add_zero]
  unfold base
  refine (Flag.leak_prod_le ..).trans ?_
  rw [Flag.leak_shift, Flag.leak_shift]

lemma d₁_snd (p : 0 ≤ k) :
    (snd X Y Z k m).d₁ (snd X' Y' Z k m) ≤ X.d₁ X' + Y.d₁ Y' := by
  have i := distance (X := X) (X' := X') (Y := Y) (Y' := Y') (Z := Z) (Z' := Z) (mk := m) p
  rw [Flag.d₁_self, mul_zero, add_zero] at i
  exact (le_add_of_nonneg_left (Flag.d₁_nonneg ..)).trans i
