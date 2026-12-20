module

public import OAI.NumberTheory.ShaAV.Seed.SpanConfig
public import OAI.NumberTheory.ShaAV.AV.Act
import OAI.NumberTheory.ShaAV.Metric.Transport
import OAI.NumberTheory.ShaFiniteness.Pad.Transport

/-!
# Transport for tube bounds

Moving sections by conjugation, one has to include an appropriate
translation to keep the tube bound. If the conjugation fixes the field
of definition of our twisted origin, this translation is trivial. We
also extend tube bounds from representatives of local places.
-/

public section

namespace SAV.Span.Config

open OAI.NumberTheory.ShaFiniteness Real OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable {X : AV} {F : Amb} {hF : X.Defined F} (c : Config hF)

lemma shift_zero (g : fixer F) (hg : Fixes g.val c.K) : c.shift g = 0 := by
  rw [shift, c.uDef g hg, sub_self]

lemma act_back (g : fixer F) (x : X) :
    X.act g.val (c.back g x) = x + c.shift g := by
  rw [back, ← X.auto_act hF, ← c.T.sub_act, c.T.act_act_inv, shift]
  abel

lemma gal_back (f : X → ℂ) (g : fixer F) (x : X) :
    X.gal g.val f (x + c.shift g) = g.val (f (c.back g x)) := by
  rw [← act_back]
  exact (hF g.property).gal_act _ _

variable [X.Standard] [X.Algebraic] [MetricKit]

private lemma tube_back (g : fixer F) (hτ : X.act g.val c.τ = c.τ)
    {e e' : Pad c.p} (h : ∀ z, (World.fin e').v (g.val z) = (World.fin e).v z)
    {x : X} (hx : c.InTube e' x) :
    c.InTube e (c.back g x) := by
  obtain ⟨t,ht,hx⟩ := hx
  have stable := hF g.property
  have hact : X.act g.val t = t := ht.elim (by rintro rfl; exact stable.act_zero)
    (by rintro rfl; exact hτ)
  have center : X.act g.val (c.T.ctr e - c.u + t) =
      (c.T.ctr e' - c.u + t) + c.shift g := by
    rw [stable.act_add, hact, ← X.auto_act hF, ← c.T.sub_act, c.T.cov e e' g h, shift]
    abel
  refine ⟨t,ht,?_⟩
  have trans (a b : X) :
      X.chord (.fin e') (X.act g.val a) (X.act g.val b) = X.chord (.fin e) a b := by
    rw [stable.chord_act]
    have rat (a : X) : X.Rat ⊤ a := fun _ => trivial
    exact (rat a).chord_eq (rat b) (fun z _ => (v_wact ..).trans (h z))
  rw [← trans, act_back, center, X.chord_add_right (c.good e')]
  exact hx

variable {d : ℕ} {B : ℝ} {f : X → ℂ}

private lemma fee_gal_shift (g : fixer F)
    {w v : World} (h : ∀ z, v.v (g.val z) = w.v z) (x : X) :
    X.fee 1 d v (X.gal g.val f) (x + c.shift g) = X.fee 1 d w f (c.back g x) := by
  rw [AV.fee, gal_back, h, AV.fee, X.meter_one, X.meter_one,
    ← act_back, (hF g.property).weight_transport h]

variable [NNData]

lemma tight_of_rep (hf : X.SmallSec 1 d X.act c.K B f)
    (ht : ∀ e, IsRep c.K e →
      ∀ x, c.InTube e x → X.fee 1 d (.fin e) f x ≤ c.target) :
    c.Tight c.K d B f := by
  refine ⟨hf,fun e' x hx => ?_⟩
  obtain ⟨e,he,ee⟩ := exists_rep c.K e'
  obtain ⟨a,ha,h⟩ := Pad.absTransport c.K e e' (fun z hz => (ee z hz).symm)
  let g : fixer F := ⟨a,ha.mono c.le⟩
  have gal : X.gal g.val f = f :=
    (hF g.property).gal_eq_iff.mpr (hf.cov _ ha)
  have eq := c.fee_gal_shift (f := f) (d := d) g (w := .fin e) (v := .fin e') h x
  rw [gal, c.shift_zero g ha, add_zero] at eq
  rw [eq]
  exact ht e he _ (c.tube_back g (c.τRat.act ha) h hx)

variable {c}

lemma Tight.gal_bound {E : Amb} (hf : c.Tight E d B f) (g : fixer F)
    (hτ : X.act g.val c.τ = c.τ) :
    (∀ w x, X.fee 1 d w (X.gal g.val f) x ≤ exp (winf B w)) ∧
    ∀ e x, c.InTube e x →
      X.fee 1 d (.fin e) (X.gal g.val f) (x + c.shift g) ≤ c.target := by
  constructor
  · intro w x
    have h (z) : w.v (g.val z) = (wact w g.val).v z := (v_wact ..).symm
    rw [← sub_add_cancel x (c.shift g), c.fee_gal_shift g h]
    exact (hf.1.bound _ _).trans_eq (by cases w <;> rfl)
  · intro e x hx
    have h (z) : (World.fin e).v (g.val z) = (World.fin (g.val.trans e)).v z := rfl
    rw [c.fee_gal_shift g h]
    exact hf.2 _ _ (c.tube_back g hτ h hx)

end SAV.Span.Config
