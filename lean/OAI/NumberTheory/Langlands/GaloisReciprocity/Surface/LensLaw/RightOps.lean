module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.LensLaw
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps

/-!
# Lens symmetry helpers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.LensLaw

variable {K : Sky} {S : Static} {F : Surface K S} {X Y : Shape K}
variable {A : Alphabet} (l : F.LensLaw) {d : Shot}

include l

theorem mul_lens_rank (h : d.On X Y) :
    d.area X Y * (F.lens d X Y).screen.rank = d.area X Y := by
  rcases (d.area_nonneg X Y).eq_or_lt with h0 | hp
  · rw [← h0, zero_mul]
  · rw [(l.lens_rank h).mpr hp, mul_one]

theorem mod_right (h : d.On X Y) : (F.right d X Y).Mod := by
  have m := l.mod_left h.flip
  unfold left at m
  rw [l.lens_flip] at m
  exact m

theorem area_right (h : d.On X Y) (y : (F.slot Y).Cut A) :
    d.area X Y * rk ((F.right d X Y).cut y) = d.contact K X.thick (F.occ y) := by
  have m := l.area_left h.flip y
  unfold left at m
  rw [l.lens_flip, Shot.area_flip, Shot.contact_flip] at m
  exact m

theorem hit_flip (d : Shot) (x : (F.slot X).Cut A) (y : (F.slot Y).Cut A) :
    F.hit d.flip x y = F.hit d y x := by
  unfold hit left right
  rw [l.lens_flip, Shot.area_flip, inf_comm]
  rfl

theorem hit_into_right {Y' : Shape K} (h : d.On X Y) (m : Y'.Starts Y)
    (x : (F.slot X).Cut A) (y : (F.slot Y').Cut A) :
    F.hit d x (F.into m y) = F.hit d x y := by
  rw [← l.hit_flip, l.hit_into h.flip, l.hit_flip]

theorem hit_top_left (h : d.On X Y) (y : (F.slot Y).Cut A) :
    F.hit d (⊤ : (F.slot X).Cut A) y = d.contact K X.thick (F.occ y) := by
  rw [hit, Beam.cut_top, top_inf_eq, l.area_right h]

theorem hit_top_right (h : d.On X Y) (x : (F.slot X).Cut A) :
    F.hit d x (⊤ : (F.slot Y).Cut A) = d.contact K (F.occ x) Y.thick := by
  rw [hit, Beam.cut_top, inf_top_eq, l.area_left h]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.LensLaw
