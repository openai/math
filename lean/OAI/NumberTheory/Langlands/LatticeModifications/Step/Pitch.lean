module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Notes

/-!
# Voltage bounds and comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

variable {s : Step n E} {t : Tag p K}
  {X Y : Coset n E (WittVector p (unitBall K)) (Witt.Frame p K)}
  {f f' f'' : Gauge n E (MF p K)} {g g' : s.Edge t.mer} {b c : ℝ}

open Edge

lemma twin_iff :
    s.Twin t f f' b ↔ ∃ g : s.Edge t.mer, Changes g f f' ∧ g.Thin b := by
  constructor
  · rintro ⟨g,hg,h⟩
    have H (e hi) (i j : s.BlockIdx e hi) : s.High e i ↔ s.High e j := by
      cases hi
      · exact iff_of_false i.property j.property
      · exact iff_of_true i.property j.property
    exact ⟨_,hg.symm,fun _ _ _ _ => (h _ _ _ (H _ _ _ _)).1,
      fun _ _ _ _ => (h _ _ _ (H _ _ _ _)).2⟩
  · rintro ⟨g,hg,h⟩
    refine ⟨_,hg.eqn.symm,fun e i j hij => ?_⟩
    by_cases hi : s.High e i
    · exact ⟨h.le e true ⟨i,hi⟩ ⟨j,hij.mp hi⟩,
        h.inv_le e true ⟨i,hi⟩ ⟨j,hij.mp hi⟩⟩
    · exact ⟨h.le e false ⟨i,hi⟩ ⟨j,hij.not.mp hi⟩,
        h.inv_le e false ⟨i,hi⟩ ⟨j,hij.not.mp hi⟩⟩

lemma Changes.twin_iff (h : Changes g f f') :
    s.Twin t f f' b ↔ g.Thin b := by
  rw [Step.twin_iff]
  exact ⟨fun ⟨_,hg,hg'⟩ => h.unique hg ▸ hg', fun hg => ⟨_,h,hg⟩⟩

lemma Twin.symm (h : s.Twin t f f' b) : s.Twin t f' f b :=
  let ⟨_,hg,hg'⟩ := twin_iff.mp h
  twin_iff.mpr ⟨_,hg.symm,hg'.inv⟩

lemma Twin.trans (h : s.Twin t f f' b) (h' : s.Twin t f' f'' c) : s.Twin t f f'' (b+c) :=
  let ⟨_,hg,hg'⟩ := twin_iff.mp h
  let ⟨_,hh,hh'⟩ := twin_iff.mp h'
  twin_iff.mpr ⟨_,hg.trans hh,hg'.mul hh'⟩

lemma Twin.mono (h : s.Twin t f f' b) (le : b ≤ c) : s.Twin t f f' c :=
  let ⟨_,hg,hg'⟩ := twin_iff.mp h
  twin_iff.mpr ⟨_,hg,hg'.mono le⟩

lemma Twin.refl (s : Step n E) (t : Tag p K) (f : Gauge n E M) : s.Twin t f f 0 :=
  twin_iff.mpr ⟨_,Changes.refl ..,thin_of_pole (by rw [map_one]; exact Gauge.Pole.one)⟩

lemma Renders.twin (hf : s.Renders t f X Y) (hf' : s.Renders t f' X Y)
    (hp : f.Pole b) (hp' : f'.Pole c) : s.Twin t f f' (b+c) :=
  let ⟨_,h⟩ := hf.changes hf'
  twin_iff.mpr ⟨_,h,thin_of_pole (h.pole hp hp')⟩

lemma Adapts.pitch_eq (h : s.Adapts t f g) (h' : s.Adapts t f g') (e hi) :
    g.pitch e hi = g'.pitch e hi := by
  apply sub_eq_zero.mp
  simpa [pitch_mul, pitch_inv, ← sub_eq_add_neg] using
    (thin_of_pole (h.diff h')).pitch_le_card e hi

lemma Adapts.voltage (h : s.Adapts t f g) :
    s.voltage t f = g.pitch s.factor false := by
  have h' : ∃ g, s.Adapts t f g := ⟨_,h⟩
  rw [Step.voltage, dite_eq_left h', h.pitch_eq h'.choose_spec, pitch, notes_det]
  rfl

def Sound (s : Step n E) (t : Tag p K) (f : Gauge n E M) := ∃ g, s.Adapts t f g

omit [CompleteSpace K] in
lemma Renders.sound (h : s.Renders t f X Y) (he : s.Modifies t.z X Y) :
    s.Sound t f := h.adapts he

omit [CompleteSpace K] in
lemma Changes.sound (h : Changes g f f') (hf : s.Sound t f) :
    s.Sound t f' :=
  let ⟨_,hg⟩ := hf
  ⟨_,h.adapts_mul hg⟩

lemma Changes.voltage (h : Changes g f f') (hf : s.Sound t f) :
    s.voltage t f' = s.voltage t f + g.pitch s.factor false := by
  obtain ⟨a,ha⟩ := hf
  rw [(h.adapts_mul ha).voltage, ha.voltage, pitch_mul]

lemma voltage_of_not_sound (hf : ¬ s.Sound t f) : s.voltage t f = 0 :=
  dite_eq_right hf

lemma voltage_le (s : Step n E) (t : Tag p K) (hf : f.Pole b) (hb : 0 ≤ b) :
    |s.voltage t f| ≤ n*b := by
  by_cases h : s.Sound t f
  · obtain ⟨g,hg⟩ := h
    rw [hg.voltage]
    exact (thin_of_pole (hg.pole hf)).pitch_le hb ..
  · rw [voltage_of_not_sound h, abs_zero]
    positivity

lemma voltage_zero (s : Step n E) (t : Tag p K) (hf : f.Pole 0) :
    s.voltage t f = 0 := by simpa using s.voltage_le t hf le_rfl

lemma Twin.voltage_le (h : s.Twin t f f' b) (hb : 0 ≤ b) :
    |s.voltage t f' - s.voltage t f| ≤ n*b := by
  obtain ⟨g,hg,hg'⟩ := twin_iff.mp h
  by_cases hf : s.Sound t f
  · rw [hg.voltage hf, add_sub_cancel_left]
    exact hg'.pitch_le hb ..
  · rw [voltage_of_not_sound hf, voltage_of_not_sound (mt hg.symm.sound hf), sub_self, abs_zero]
    positivity

end OAI.NumberTheory.Langlands.LatticeModifications.Step
