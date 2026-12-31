module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.UL.WindowUL

/-!
# Cross-pay: an image gap at two arbitrary flags
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build


section
variable {L : Type} [Lattice L] [Ranked L] (F : Clip L)

def crossPay (F : Clip L) (x y : L) := gap (F.img x y) y

theorem cross_nonneg (x y) : 0 ≤ crossPay F x y := gap_nonneg ..

theorem cross_gap (x y) : crossPay F x y ≤ gap x y := by
  simpa [crossPay] using F.gap_img_left x y y

theorem cross_left (x y z) :
    crossPay F x z ≤ crossPay F y z + gap x y := by
  rw [add_comm]
  exact (gap_triangle _ (F.img y z) z).trans (add_le_add (F.gap_img_left ..) le_rfl)

theorem cross_sup (x y) : crossPay F (x ⊔ y) y = crossPay F x y := by
  rw [crossPay,F.img_sup_self]
  rfl

theorem cross_inf (x y) : crossPay F x (x ⊓ y) = crossPay F x y := by
  rw [crossPay,crossPay,F.gap_img le_rfl le_rfl,F.gap_img le_rfl le_rfl]
  have t := F.pre_inf x y x x
  rw [inf_idem,F.pre_self] at t
  rw [t,inf_eq_right.mpr (F.pre_le ..)]


theorem cross_add (x y) :
    crossPay F (x ⊔ y) (x ⊓ y) = crossPay F x (x ⊓ y) + crossPay F y (x ⊓ y) := by
  let z := x ⊓ y
  have i : F.img x z ⊓ F.img y z = z :=
    le_antisymm (inf_le_inf ((F.img_le ..).trans (sup_le le_rfl inf_le_left))
      ((F.img_le ..).trans (sup_le le_rfl inf_le_right))) (le_inf (F.le_img ..) (F.le_img ..))
  simp only [crossPay,gap,inf_eq_right.mpr (F.le_img _ _)]
  have t := F.img_sup x y z z
  rw [sup_idem] at t
  have r := rk_sup_add_rk_inf (F.img x z) (F.img y z)
  rw [← t,i] at r
  unfold z at r
  linarith

theorem cross_blend [Window L] (h : F.Stationary) (t : Fraction) (x y z w) :
    crossPay F (blend t x y) (blend t z w) ≤
    (1-t.val)*crossPay F x z + t.val*crossPay F y w :=
  (gap_mono_left (h.img_blend ..) _).trans (gap_blend_le ..)

end

namespace UL

open Filter Topology
variable {N : Type} {u : Ultrafilter N} {L : N → Type}
  [∀ i, Lattice (L i)] [∀ i, Ranked (L i)]

def Approx (u : Ultrafilter N) (x y : ∀ i, L i) := Under u x y ∧ Under u y x

variable {x y z w : ∀ i, L i}

theorem Approx.symm (h : Approx u x y) : Approx u y x := ⟨h.2,h.1⟩

theorem Approx.refl : Approx u x x := ⟨.refl,.refl⟩

theorem Approx.img (h : Approx u x y) (k : Approx u z w) (F : ∀ i, Clip (L i)) :

    Approx u (fun i => (F i).img (x i) (z i)) (fun i => (F i).img (y i) (w i)) :=
  ⟨h.1.img k.1 _,h.2.img k.2 _⟩

theorem Approx.gaps {c : ℝ} (h : Approx u x y) (k : Approx u z w)
    (a : Tendsto (fun i => gap (x i) (z i)) u (𝓝 c)) :
    Tendsto (fun i => gap (y i) (w i)) u (𝓝 c) := by
  have l := a.sub (h.1.add k.2)
  have r := a.add (h.2.add k.1)
  rw [sub_zero] at l; rw [add_zero] at r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l r ?_ ?_
  · intro i; dsimp
    linarith only [gap_triangle (x i) (y i) (z i),gap_triangle (y i) (w i) (z i)]
  · intro i; dsimp
    linarith only [gap_triangle (y i) (x i) (w i),gap_triangle (x i) (z i) (w i)]

theorem Approx.cross {F : ∀ i, Clip (L i)} {c : ℝ}
    (h : Approx u x y) (k : Approx u z w)
    (a : Tendsto (fun i => crossPay (F i) (x i) (z i)) u (𝓝 c)) :
    Tendsto (fun i => crossPay (F i) (y i) (w i)) u (𝓝 c) :=
  (h.img k _).gaps k a

end UL
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
