module
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Music
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Wire.Imitate

import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.ConsoleOps

/-!
# Small and large lists on the same signals

Sharp analysis uses tiny palettes even when hidden words are shifted on
vastly larger scales; this works for row recurrence because cancellation
uses only *small* linear coefficients (small auxiliary primes) and the
forward-only decoding relation. Other uses need less quantitative precision.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch Filter Real
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} {U : UFrame I}

namespace Channel
variable (c : Channel) (s : Frame U)

def far (c : Channel) : ℕ := match c with | sharp => 3 | broad => 93

def focus : Focus U where
  K := U.cls fun i => exp ((s i).M ^ c.near)
  T := U.cls fun i => exp ((s i).M ^ c.far)
  huge := by cases c <;> simp only [near] <;> growth [s.huge]
  gap := by cases c <;> simp only [near,far] <;> growth [s.huge]
  pos := by growth [s.huge]


lemma lower :
    (U.cls fun i => exp ((s i).M ^ 2)) ≤ (c.focus s).K := by
  cases c <;> simp only [focus, near] <;> growth [s.huge]

lemma upper :
    (c.focus s).K ≤ (U.cls fun i => exp ((s i).M ^ 92)) := by
  cases c <;> simp only [focus, near] <;> growth [s.huge]

lemma broad_K :
    (broad.focus s).K = (U.cls fun i => exp ((s i).M ^ 92)) := rfl

end Channel

namespace Modem

open Analysis.Langlands

variable {m : Modem E} {s : Frame U} (k : m.Fleet s)

abbrev Fleet.wire (k : m.Fleet s) (c : Channel) :
    Wire m.θ m.d (fun i => m.depth (s i)) (fun i => m.band (s i)) U :=
  ⟨k,c.focus s⟩

namespace Works

variable {k} (h : m.Works k)
include h

lemma sharp (c : Channel) : (k.wire c).Sharp := by
  have hw : ∀ᶠ i in U.f, (k i).W = exp ((s i).M ^ 88) :=
    h.mono fun _ hi => hi.wave
  constructor
  · change Moderate (c.focus s).K ((U.cls fun i => (k i).W)⁻¹)
    growth [s.huge,hw,c.lower s]
  · change 0 < (U.cls fun i => (k i).W)
    growth [hw]
  · refine ⟨_,_,_,_,_,?_,?_,h.mono (fun _ hi => hi.cost)⟩
    · change Moderate (c.focus s).K _
      growth [s.huge,c.lower s]
    · change Moderate (c.focus s).K _
      growth [s.huge,c.lower s]

open Channel

lemma wide : (k.wire .broad).Broad := by
  refine ⟨h.sharp _,?_,?_,?_,?_⟩
  · change Moderate (broad.focus s).K (U.cls fun i => (k i).W)
    have hw : ∀ᶠ i in U.f, (k i).W = exp ((s i).M ^ 88) :=
      h.mono fun _ hi => hi.wave
    rw [broad_K]
    growth [s.huge,hw]
  · change Moderate (broad.focus s).K
      ((U.cls fun i => (m.band (s i) : ℝ)) / U.cls (fun i => m.vol (s i)))
    rw [broad_K]
    growth [s.huge,m.band_top s,m.vol_one s,m.band_above s]
  · change Moderate (broad.focus s).K
      ((U.cls fun i => m.vol (s i)) / U.cls (fun i => (m.band (s i) : ℝ)))
    growth [s.huge,m.band_above s,m.vol_one s,broad.lower s]
  · intro z
    have hz : ∀ᶠ i in U.f, |(k i).val (z i)| ≤ m.vol (s i) * exp ((s i).M ^ 87) := by
      filter_upwards [h] with i hi
      simpa [Kick.val] using (hi.cost.small (z i)).near
    change Moderate (broad.focus s).K ((U.cls fun i => (k i).val (z i)) /
      U.cls (fun i => (m.band (s i) : ℝ)))
    rw [broad_K]
    growth [s.huge,hz,m.band_above s,m.vol_one s]

end Works

namespace Fleet

lemma fine (c : Channel) {f : I → ℝ}
    (h : ∀ᶠ i in U.f, |f i| ≤ exp (-((s i).M ^ 109))) : (k.wire c).Fine (U.cls f) := by
  change Negligible (c.focus s).K ((U.cls f) * (U.cls fun i => (m.band (s i) : ℝ)))
  growth [s.huge,c.upper s,c.lower s,h,m.band_cap s,m.band_one s]

lemma bounded {β : Wire.Point m.d I}
    (h : ∀ᶠ i in U.f, ∀ j, |β i j| ≤ exp ((s i).M ^ 83)) :
    (k.wire .broad).Bounded β := by
  intro j
  have hj : ∀ᶠ i in U.f, |β i j| ≤ exp ((s i).M ^ 83) := h.mono fun _ hi => hi j
  change Moderate (Channel.broad.focus s).K (U.cls fun i => β i j)
  rw [Channel.broad_K]
  growth [s.huge,hj]

lemma tone {c : Channel} {x : I → m.θ.Local}
    (h : ∀ᶠ i in U.f, m.Tuned (s i) c (x i)) :
    (k.wire c).radio.Tone x := by
  have hu : Moderate (c.focus s).K (U.cls fun i => c.budget (s i)^2) := by
    change Moderate (c.focus s).K ((c.focus s).K ^ 2)
    growth [(c.focus s).huge]
  refine ⟨⟨_,hu,h.mono fun _ hi => hi.paid⟩, ?_⟩
  have hv : ∀ᶠ i in U.f, |m.θ.real (x i)| ≤ c.budget (s i)^2 :=
    h.mono fun _ hi => hi.real
  change Moderate (c.focus s).K (U.cls fun i => m.θ.real (x i))
  growth [hu,hv,(c.focus s).huge]

variable {J : Type} [Fintype J]

private lemma sum_small {x : J → ℝ} {p q : ℝ}
    (h : ∀ j, |x j| ≤ p*q) : |∑ j, x j| ≤ Fintype.card J * (p*q) :=
  (Finset.abs_sum_le_sum_abs ..).trans <|
    (Finset.sum_le_sum (fun j _ => h j)).trans_eq (by simp)

private lemma product_small {x y p q : ℝ} (hx : |x| ≤ p) (hy : |y| ≤ q) :
    |x*y| ≤ p*q := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma clap_error (m : Modem E) (s : Frame U) :
    ∀ᶠ i in U.f, ∀ x α β, m.Clap (s i) x α β →
      |α ⬝ᵥ β - m.θ.real x| ≤ exp (-((s i).M ^ 109)) := by
  have bound : ∀ᶠ i in U.f,
      (Fintype.card (Fin m.d) : ℝ) * (exp (-((s i).M ^ 110)) * exp ((s i).M ^ 83)) +
      (Fintype.card (Fin m.d) : ℝ) * (exp ((s i).M ^ 83) * exp (-((s i).M ^ 110))) ≤
        exp (-((s i).M ^ 109)) := by growth [s.huge]
  filter_upwards [bound] with i h x α β hc
  obtain ⟨α',β',ha,hb,he⟩ := hc
  rw [← he]
  refine (abs_sub_le _ (α' ⬝ᵥ β) _).trans (le_trans ?_ h)
  rw [← sub_dotProduct, ← dotProduct_sub]
  refine add_le_add (sum_small ?_) (sum_small ?_)
  · exact fun j => product_small (ha.error j) (hb.encoded j)
  · exact fun j => product_small (ha.actual j) (hb.error j)

lemma mimic {c : Channel} {x : I → J → m.θ.Local}
    {α : I → m.Note} {β : I → J → m.Note}
    (h : ∀ᶠ i in U.f, m.Rhyme (s i) c (x i) (α i) (β i)) :
    (k.wire c).Mimic α (fun j i => β i j) (fun j i => x i j) := by
  refine ⟨fun j => k.tone (h.mono fun _ hi => hi.1 j),fun l => ?_⟩
  suffices hz : (k.wire c).Fine (U.cls fun i =>
      α i l - ∑ j, m.θ.real (x i j) * β i j l) by
    refine Eq.mpr (congrArg (k.wire c).Fine ?_) hz
    unfold Wire.vec Radiogram.real
    ultra with i
    rfl
  apply k.fine
  have bound : ∀ᶠ i in U.f, exp (-((s i).M ^ 110)) +
      Fintype.card J * (c.budget (s i) ^ 2 * exp (-((s i).M ^ 110))) ≤
        exp (-((s i).M ^ 109)) := by
    cases c <;> simp only [Channel.budget,Channel.near] <;> growth [s.huge]
  filter_upwards [h,bound] with i hi hh
  obtain ⟨ht,α',β',ha,hb,he⟩ := hi
  refine (abs_sub_le _ (α' l) _).trans ((add_le_add (ha.error l) ?_).trans hh)
  rw [he,Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine sum_small fun j => ?_
  rw [Pi.smul_apply,smul_eq_mul, ← mul_sub]
  exact product_small (ht j).real (by rw [abs_sub_comm]; exact (hb j).error l)

end Fleet
end Modem
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
