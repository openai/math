module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Stamps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Charge
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Zones

/-!
A localization of part of the fee defect to a pointwise loss function.
No dependence here on contact measures etc.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open _root_.MeasureTheory Tiles Angular

variable {K : Sky} {S : Static} {F : Surface K S} {X : Shape K}
    {E : Type*} [MeasurableSpace E]

/-- Data of an overlap law. -/
structure Sensor (F : Surface K S) (X : Shape K) {E : Type*} [MeasurableSpace E]
    (μ : Measure E) where
  ol {A : Alphabet} (x y : (F.slot X).Cut A) : E → ℝ
  walk (e : E) : Setoid K.Z

namespace Sensor

variable {μ : Measure E} (s : Sensor F X μ)

/-- Remainder after localization. -/
def rest {A} (x y : (F.slot X).Cut A) : ℝ :=
  defect x y - ∫ e, s.ol x y e ∂μ

/-- The overlap identities needed to trade rotations for loss in bills. -/
structure Responds (L : ℝ) : Prop where
  nn {A} (x y : (F.slot X).Cut A) (e : E) : 0 ≤ s.ol x y e
  int {A} (x y : (F.slot X).Cut A) : Integrable (s.ol x y) μ
  rest_nn {A} {x y : (F.slot X).Cut A}
    (hx : Paid x) (hy : Paid y) (hd : x ⊓ y = ⊥) : 0 ≤ s.rest x y
  rest_mono {A} {x y x' y' : (F.slot X).Cut A}
    (hx : Paid x) (hy : Paid y) (hx' : Paid x') (hy' : Paid y')
    (hd : x' ⊓ y' = ⊥) (le₁ : x ≤ x') (le₂ : y ≤ y') :
    s.rest x y ≤ s.rest x' y'
  lip {A} (x y x' y' : (F.slot X).Cut A) (e : E) :
    s.ol x y e - s.ol x' y' e ≤ L * (rdist x x' + rdist y y')
  rot {A} (x y : (F.slot X).Cut A) (g : Equiv.Perm A) (e : E) :
    s.ol ((F.slot X).push (pull g) x) ((F.slot X).push (pull g) y) e = s.ol x y e
  island {p q : Shutter K} {e : E}
    (h : ∀ z ∈ p.set, ∀ w ∈ q.set, ¬ (s.walk e).r z w)
    {A} (x y : (F.slot X).Cut A) :
    s.ol ((p ⊔ q).cut x) ((p ⊔ q).cut y) e =
      s.ol (p.cut x) (p.cut y) e + s.ol (q.cut x) (q.cut y) e

variable {s} {L : ℝ}

open Shutter

/-- Orbit rotation incurs no local change. -/
theorem Responds.orbit (h : s.Responds L) (hf : F.SlotLaw)
    {px : Pixel X} {e : E} (ho : Zones.ByOrbit px (s.walk e))
    (p q : Shutter K) {A : Alphabet} (g : px.pane → Equiv.Perm A) (x : (F.slot X).Flag A) (t : ℝ) :
    s.ol (p.cut ((px.rotate g x).ge t)) (q.cut ((px.rotate g x).ge t)) e =
      s.ol (p.cut (x.ge t)) (q.cut (x.ge t)) e := by
  classical
  obtain ⟨f, hm, hc, hp⟩ := ho
  let a : Stamps K px.pane := ⟨f, hm⟩
  let y := (px.rotate g x).ge t
  suffices hu : ∀ u : Finset px.pane,
      s.ol ((a.part u).cut (p.cut y)) ((a.part u).cut (q.cut y)) e =
      s.ol ((a.part u).cut (p.cut (x.ge t))) ((a.part u).cut (q.cut (x.ge t))) e by
    simpa only [Stamps.univ, top_cut hf] using hu Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty => simp [bot_cut hf]
  | @insert i u hi ih =>
    have he : ∀ z ∈ (a.part {i}).set, ∀ w ∈ (a.part u).set, ¬ (s.walk e).r z w := by
      simp only [a, Stamps.set_part, Finset.mem_singleton, Set.mem_ofPred]
      rintro z rfl w hw he
      rw [← hc _ _ he] at hw
      exact hi hw
    have hh (p : Shutter K) :
        (a.part {i}).cut (p.cut y) =
        (F.slot X).push (pull (g i)) ((a.part {i}).cut (p.cut (x.ge t))) := by
      rw [← inf_cut _ _ hf, ← inf_cut _ _ hf]
      apply cut_rot hf px x g t a hp
      exact fun z hz => Finset.mem_singleton.mp hz.1
    rw [← Finset.singleton_union, a.union, h.island he, h.island he, ih, hh p, hh q, h.rot]

end Sensor
end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
