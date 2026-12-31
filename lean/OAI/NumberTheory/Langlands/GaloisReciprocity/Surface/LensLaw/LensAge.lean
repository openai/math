module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.LensLaw.RightOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Layer
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# The two clocks on a lens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.LensLaw

open _root_.MeasureTheory

variable {K : Sky} {S : Static} {F : Surface K S} (l : F.LensLaw)
variable {X Y : Shape K} {d : Shot} {A : Alphabet}

include l

theorem hit_early_left (h : d.On X Y) (t : ℝ) (y : (F.slot Y).Cut A) :
    F.hit d (F.early X t) y =
      max (min t 1) 0 * d.contact K X.thick (F.occ y) := by
  have h' : d.On (X.head t) Y := ⟨h.valid, h.left.starts (X.head_starts t), h.right⟩
  rw [early, l.hit_into h, l.hit_top_left h']
  exact d.contact_smul_left ..

theorem rk_early_left (h : d.On X Y) (t : ℝ) (y : (F.slot Y).Cut A) :
    rk ((F.left d X Y).cut (F.early X t) ⊓ (F.right d X Y).cut y) =
      max (min t 1) 0 * rk ((F.right d X Y).cut y) := by
  rcases (F.lens d X Y).screen.rank_spec with h0 | h1
  · let R := (F.lens d X Y).screen
    rw [R.trivial_cut h0 (_ ⊓ _), R.trivial_cut h0 ((F.right d X Y).cut y),
      Rack.rk_top, h0, mul_zero]
  · apply mul_left_cancel₀ ((l.lens_rank h).mp h1).ne'
    rw [← hit, l.hit_early_left h, ← l.area_right h, mul_left_comm]

variable (s : F.SlotLaw)

include s

theorem isAge_left (h : d.On X Y) :
    (F.lens d X Y).screen.IsAge (A := A) ((F.left d X Y).flag (F.age X)) where
  bare := (s.isAge X).bare.flag _
  rk_ge t := by
    have eq := l.rk_early_left h (-t) (⊤ : (F.slot Y).Cut A)
    rw [Beam.cut_top, inf_top_eq, Rack.rk_top] at eq
    rw [Beam.ge_flag, s.ge_age, eq, mul_comm]

theorem isAge_right (h : d.On X Y) :
    (F.lens d X Y).screen.IsAge (A := A) ((F.right d X Y).flag (F.age Y)) := by
  have hr := l.isAge_left (A := A) s h.flip
  unfold left at hr
  rw [l.lens_flip] at hr
  exact hr

/-- Independence even from arbitrary opposite-end inputs. -/
theorem pairLaw_age_left (h : d.On X Y) (T : (F.slot Y).Flag A) :
    ((F.left d X Y).flag (F.age X (A := A))).pairLaw ((F.right d X Y).flag T) =
      ageLaw.prod ((F.right d X Y).flag T).law := by
  refine Score.pairLaw_unique _ _ ⟨inferInstance, fun u v => ?_⟩
  rw [measureReal_def, Measure.prod_prod, ageLaw_Ici, ENNReal.toReal_mul, ENNReal.toReal_ofReal',
    ← measureReal_def, Score.law_real_Ici, Beam.ge_flag, Beam.ge_flag, s.ge_age, l.rk_early_left h]

theorem pairLaw_age_right (h : d.On X Y) (T : (F.slot X).Flag A) :
    ((F.right d X Y).flag (F.age Y (A := A))).pairLaw ((F.left d X Y).flag T) =
      ageLaw.prod ((F.left d X Y).flag T).law := by
  have hr := l.pairLaw_age_left s h.flip T
  unfold left right at hr
  rw [l.lens_flip] at hr
  exact hr

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.LensLaw
