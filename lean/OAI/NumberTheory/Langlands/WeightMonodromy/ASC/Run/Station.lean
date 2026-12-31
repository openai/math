module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Game
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bands
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.LensLaw.RightOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps

/-!
# Station geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open GaloisReciprocity

variable {K : Sky}

/-- Nonzero lens area between columns implies contact of labels. -/
theorem meets {b c : Plate} {s t : Side} {g h : K.G} {p : Nat.Primes}
    (harea : 0 < (shot p).area (b.col s g) (c.col t h)) :
    Meets K p g h := by
  by_contra hn
  apply harea.ne'
  rw [← Shot.area_flip, Shot.area, Shot.contact_eq_const (c := 0)]
  · ring
  refine .of_forall fun z hz k => ?_
  have e : z.2 = h := by
    by_contra hne
    simp [Plate.col, Profile.coe_bar, Set.indicator, hne] at hz
  have hne : h * (k * K.frob p * k⁻¹) ≠ g := fun e => hn ⟨k, e.symm⟩
  simp [Plate.col, Profile.coe_bar, Set.indicator, Shot.jump, Shot.flip, shot,
    Sky.disp, e, hne]

section Uniform

variable {d : Shot} {X Y : Shape K} {c : ℝ}

private def Uniform (d : Shot) (X Y : Shape K) (c : ℝ) : Prop :=
  ∀ z, X.thick z ≠ 0 → ∀ k, Y.thick (z * d.jump K k) = c

private theorem Uniform.area (u : Uniform d X Y c) :
    d.area X Y = d.factor * c * X.thick.moment :=
  d.contact_eq_const (.of_forall u)

variable {S : Static} {F : Surface K S} {A : Alphabet}

private theorem Uniform.cut (u : Uniform d X Y c) (sl : F.SlotLaw)
    (side : X.side = .high) (x : (F.slot X).Cut A) :
    d.contact K (F.occ x) Y.thick = d.area X Y * rk x := by
  have e : (F.occ x).moment = X.thick.moment * rk x := by
    have h := sl.len_eq x
    unfold Surface.len Shape.mass at h
    rw [side] at h
    exact h.symm
  rw [u.area, mul_assoc, ← e]
  refine d.contact_eq_const ((sl.occ_le x).mono fun z hz hx => u z ?_)
  exact ((lt_of_le_of_ne' ((F.occ x).nonneg_apply z) hx).trans_le hz).ne'

end Uniform

variable {S : Static} {I : Type} [Fintype I]
  {F : Surface K S} {P : Palette S K.G I} {E : Engine F P}
  {k : Knobs} {q : I → Nat.Primes}

variable {L : Plate}

namespace Ready

variable (h : Ready k E q) (hc : Cell k L) (i : I)
include h

private theorem uniform_left :
    Uniform (shot (q i)) (L.X K .high) ((station k L (q i)).X K .high) k.r := by
  intro z hz g
  obtain ⟨e,e'⟩ := in_plate hz
  rw [thick_apply, ite_eq_left]
  · exact max_eq_left h.r.le
  · simp [Shot.jump, shot, Sky.disp, station, sub_eq_add_neg, e, e']

include hc

private theorem uniform_right :
    Uniform (shot (q i)).flip ((station k L (q i)).X K .high) (L.X K .high) k.a := by
  intro z hz g
  obtain ⟨e,e'⟩ := in_plate hz
  rw [thick_apply, ite_eq_left, hc.age, max_eq_left h.a.le]
  simpa [Shot.jump, Shot.flip, shot, Sky.disp] using
    (And.intro (sub_lt_iff_lt_add.mp e) (le_sub_iff_add_le.mp e'))

theorem area_le :
    k.area ≤ (shot (q i)).area (L.X K .high) ((station k L (q i)).X K .high) := by
  rw [← Shot.area_flip, (h.uniform_right hc i).area]
  unfold Knobs.area
  exact mul_le_mul (mul_le_mul_of_nonneg_right (h.qs i).1 h.a.le)
    (h.mass_le hc i) h.mass.le (mul_pos (h.t.trans_le (h.qs i).1) h.a).le

variable {A : Alphabet}

theorem star_on : (shot (q i)).On (L.X K .high) ((station k L (q i)).X K .high) :=
  (h.star hc).on i

theorem exact_left (x : (F.slot (L.X K .high)).Cut A) :
    rk ((F.left (shot (q i)) _ ((station k L (q i)).X K .high)).cut x) = rk x := by
  apply mul_left_cancel₀ (h.area.trans_le (h.area_le hc i)).ne'
  rw [h.lens.area_left (h.star_on hc i), (h.uniform_left i).cut h.slot rfl]

theorem exact_right (y : (F.slot ((station k L (q i)).X K .high)).Cut A) :
    rk ((F.right (shot (q i)) (L.X K .high) _).cut y) = rk y := by
  apply mul_left_cancel₀ (h.area.trans_le (h.area_le hc i)).ne'
  rw [h.lens.area_right (h.star_on hc i), ← Shot.contact_flip,
    (h.uniform_right hc i).cut h.slot rfl, Shot.area_flip]

end Ready

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run
