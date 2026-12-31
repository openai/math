module

import OAI.NumberTheory.Langlands.CAT0Basic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.PairGear
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Gear
import OAI.NumberTheory.Langlands.EN.Grade
import OAI.NumberTheory.Langlands.SplitTest
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.EN.CapPair
import OAI.NumberTheory.Langlands.CapMetric
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceTape
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceBoard

/-! # Local Passage and Pairing inputs -/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN MT Lab _root_.Filter

private lemma alph (X : L) : ∃ A : AL, Nonempty (X ≃ A) := by
  let := Fintype.ofFinite X
  let : NeZero (Fintype.card X) := ⟨Fintype.card_pos.ne'⟩
  exact ⟨.ofFinite (Fin (Fintype.card X)),⟨Fintype.equivFin X⟩⟩

public theorem gear : Gear where
  test_fst x C f z := (splitRetraction_grade _).test_fst x C ⟨f, trivial⟩ z
  test_snd x C f z := (splitRetraction_grade _).test_snd x C ⟨f, trivial⟩ z
  grade_cost h x := by
    unfold cost
    linarith only [lon_grade x, mul_le_mul_of_nonneg_left (norm_sq_grade x) h]
  low_prod {G} _ {X Y x y t} hx hy C f := by
    obtain ⟨A,⟨e⟩⟩ := alph X
    obtain ⟨B,⟨d⟩⟩ := alph Y
    have h := ((hx A ⟨e,trivial⟩).prod (hy B ⟨d,trivial⟩)).comp C
      ⟨fun ab => f (e.symm ab.1,d.symm ab.2),trivial⟩
    convert h using 1
    ext ⟨a,b⟩
    change f _ = f (_, _)
    simp

  post {G} _ {X x A C f} g {t} h :=
    show Low C _ x t from (show Low A ⟨f,trivial⟩ x t from h).comp C ⟨g,trivial⟩
  lon_interp x _ h := by rw [EN.lon_interp 0 x h.1 h.2, lon_zero, mul_zero, zero_add]
  emit_interp hx hy _ := hx.interp hy _
  low_interp hx hy _ B f := (hx B f).interp (hy B f) _
  board hq hz := by
    obtain ⟨b,hq',hz'⟩ := ((eventually_all.2 (fun i => (hq i).eventually_board)).and
      (ReadsOnly.eventually_board hz)).exists
    exact ⟨b,⟨b.tape⟩,hq',hz'⟩

variable {G : Geo finiteKit} {A : AL} {X : L}

private def shearR (A : AL) (f : X → A) : Gate (A.lab.prod X) (A.lab.prod X) :=
  (Gate.swap A.lab X).trans ((shear A ⟨f,trivial⟩).symm.trans (.swap X A.lab))

private lemma joined_r (r : Em G A) (x : State G X) (f : X → A) :
    joined r x f = push (shearR A f) (r.state ⊗ₑ x) := by
  rw [shearR, push_trans, push_swap, joined]

private lemma promote_more [Split G]
    (r : Em G A) (x : State G X) (f : X → A) {B} (z : State G B) :
    promote r (x ⊗ₑ z) (fun a => f a.1) = promote r x f ⊗ₑ z := by
  have h : push (.assoc A.lab X B) (joined r x f ⊗ₑ z) =
      joined r (x ⊗ₑ z) (fun a => f a.1) := by
    have e : ((shearR A f).prod (.refl B)).trans (.assoc A.lab X B) =
        (Gate.assoc A.lab X B).trans (shearR A (fun a => f a.1)) := by
      ext; rfl
    rw [joined_r, joined_r, ← push_assoc, ← push_trans, ← e,
      push_trans, push_prod, push_refl]
  rw [promote, ← h, (splitRetraction_grade G).append_snd]
  rfl

private lemma promote_error [Split G] (r : Em G A) (x : State G X) (f : X → A)
    {w : State G X} (hw : LowAll w 0) :
    dist (promote r x f) w ^ 2 ≤ dist x w ^ 2 + dist r.state 0 ^ 2 := by
  have k := hw A ⟨f,trivial⟩
  rw [Low, Emit, anchor_zero] at k
  have e : (0 : State G A.lab) ⊗ₑ w =
      push ((shear A ⟨f,trivial⟩).symm.trans (.swap X A.lab)) (w ⊗ₑ 0) := by
    rw [push_trans, ← k, push_symm_push, push_swap]
  have h := dist_grade_snd_le (joined r x f) (0 ⊗ₑ w)
  rw [grade_tens, joined, e, dist_push] at h
  rw [← dist_tens_sq]
  exact pow_le_pow_left₀ dist_nonneg h _

public theorem pairGear : PairGear where
  interp_right x y a b _ ht := by
    rw [interp_tens, interp_self, anchor, interp_warm _ _ _ _ ht.1 ht.2]
  grade_fst z a := by
    have h := dist_grade_fst_le z (a ⊗ₑ 0)
    rw [grade_tens] at h
    exact pow_le_pow_left₀ dist_nonneg h _
  ceiling {G} _ _ {A z r t} hz hr := pairing_le_high (hz A _) hr
  robust r x f := by
    have := gear
    refine ⟨maintains_promote r x f, dist r.state 0 ^ 2, ?_⟩
    intro B z w h
    rw [← promote_more]
    exact promote_error _ _ _ h

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
