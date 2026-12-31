module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Parade.Display

/-!
# Base + sticker

Extract the concentric-tube property at the site level, before
relating it to poses. The active region is a union of cylinders:
varying only a designated string, if the sticker applies at depth
t, some center near the string at t entitles every location near the
same center through any depth r to receive the sticker at r.

For contact, use the string in the opposite slot as center.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

open Worth

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

variable {X : Type*}

open Classical in
structure Canal (s : Spire l) (sat : X → s.q.Pair) (held : X → X → Prop)
    (base : X → ℝ) (active : ℝ → X → Prop) (j T : ℝ)
    (fee : ℝ → X → ℝ) : Prop where
  speed : 0 ≤ j
  cheap : 0 ≤ base ∧ ∃ c : ℝ, ∀ x, base x ≤ c
  formula : ∀ t ∈ Set.Icc 0 T, ∀ x,
    fee t x = base x + if active t x then j*t else 0
  fixed (x y) : held x y → base x = base y
  axis : ∀ t ∈ Set.Ioc 0 T, ∀ x, active t x →
    ∃ b, s.q.Contact s.w t b ((sat x).string false) ∧
      ∀ r ∈ Set.Ioc 0 T, ∀ y, held x y → (sat x).label = (sat y).label →
        s.q.Contact s.w r b ((sat y).string false) → active r y

variable {s : Spire l}

namespace Canal

variable {sat : X → s.q.Pair} {held : X → X → Prop} {base : X → ℝ} {active : ℝ → X → Prop}
  {j T : ℝ} {fee : ℝ → X → ℝ}
  (h : Canal s sat held base active j T fee)

include h

lemma zero (ht : 0 ≤ T) (x) : fee 0 x = base x := by
  simp [h.formula _ ⟨le_rfl,ht⟩]

lemma low {t} (ht : t ∈ Set.Icc 0 T) (x) : base x ≤ fee t x := by
  rw [h.formula t ht]
  apply le_add_of_nonneg_right
  split
  · exact mul_nonneg h.speed ht.1
  · exact le_rfl

lemma high {t} (ht : t ∈ Set.Icc 0 T) (x) : fee t x ≤ base x + j*t := by
  rw [h.formula t ht]
  exact add_le_add_right (by split; exact le_rfl; exact mul_nonneg h.speed ht.1) _

lemma baseline {t} (ht : t ∈ Set.Icc 0 T) (x) : fee 0 x ≤ fee t x := by
  rw [h.zero (ht.1.trans ht.2)]; exact h.low ht x

lemma bounded : ∃ c : ℝ, 0 ≤ c ∧ ∀ t ∈ Set.Icc 0 T, ∀ x, fee t x ∈ Set.Icc 0 c := by
  obtain ⟨b,hb⟩ := h.cheap.2
  refine ⟨max 0 (b+j*T), le_max_left .., fun t ht x =>
    ⟨(h.cheap.1 x).trans (h.low ht x), (h.high ht x).trans ?_⟩⟩
  exact le_max_of_le_right (add_le_add (hb x) (mul_le_mul_of_nonneg_left ht.2 h.speed))

end Canal

/-- A selected slot. -/
def atSide (side : Bool) (x : s.Pair) : s.q.Pair := if side then x.2 else x.1

def active (s : Spire l) (a : Worth.Mask S) (t : ℝ) (x : s.Pair) : Prop :=
  ∃ g ∈ a, x.1.Link x.2 s.w t g

lemma canal_endpt {Ω : Worth.Mask S} {e : Eagle s Ω} (h : e.Valid) (side)
    {f : e.P.O.Fee} (hf : e.P.O.Valid f) (a) {j} (hj : 0 ≤ j) (T) :
    Canal s (atSide (!side)) (fun x y => atSide side x = atSide side y)
      (e.toll side f) (active s (Ω ⊓ a)) j T (endpt e side f a j) := by
  refine ⟨hj, ⟨fun _ => hf.nonneg h.province.no_credit _, ?_⟩, fun _ _ _ => rfl, ?_, ?_⟩
  · obtain ⟨b,-,hb⟩ := h.province.sound.bounded hf.mem
    exact ⟨b,fun _ => hb _⟩
  · intro x y he
    change f (e.P.site _ (atSide side x)) = f (e.P.site _ (atSide side y))
    rw [he]
  · intro t ht x hx
    obtain ⟨g,hg,hl,_,hc⟩ := hx
    cases side
    · refine ⟨x.1.string false,hc,?_⟩
      intro r hr y (he : x.1 = y.1) (he' : x.2.label = y.2.label) hy
      exact ⟨g,hg,by rw [←he,←he']; exact hl, rfl, by rw [←he]; exact hy⟩
    · refine ⟨x.2.string false, Tags.String.Contact.symm hc, ?_⟩
      intro r hr y (he : x.2 = y.2) (he' : x.1.label = y.1.label) hy
      exact ⟨g,hg,by rw [←he,←he']; exact hl, rfl, by rw [←he]; exact Tags.String.Contact.symm hy⟩

variable {y : ℕ → S.QuakeShape} {v : Venue l y} {Z : Finset ℕ}

structure OnSlot (s : Spire l) (sat : X → s.q.Pair) (held : X → X → Prop)
    (site : v.Pose Z → X) (z : Z) : Prop where
  agrees : v.quake z = s.q
  reads (x) : sat (site x) = Spire.castPair agrees (x.pair z)
  carries (x y) : (∀ i, i ≠ z → x.pair i = y.pair i) → held (site x) (site y)

lemma atSide_both (hs : s.Stays v) (e : Z = s.slots)
    (x : v.Pose Z) (side : Bool) (hz : s.slot side ∈ Z) :
    atSide side (hs.both e x) = hs.single side hz x := by
  cases side <;> rfl

lemma onSlot_both (hs : s.Stays v) (e : Z = s.slots)
    (hne : s.x ≠ s.y) (side : Bool) :
    OnSlot s (atSide (!side)) (fun x y => atSide side x = atSide side y)
      (hs.both e) ⟨s.slot (!side), by rw [e]; exact s.slot_mem _⟩ where
  agrees := hs.at_slot _
  reads x := atSide_both hs e x _ _
  carries x y h := by
    have hz : s.slot side ∈ Z := e.symm ▸ s.slot_mem side
    rw [atSide_both hs e x side hz, atSide_both hs e y side hz,
      Spire.Stays.single, Spire.Stays.single, h]
    exact fun he => (show s.slot side ≠ s.slot (!side) from
      by cases side; exact hne; exact hne.symm) (congrArg Subtype.val he)

lemma onSlot_single (hs : s.Stays v) (side : Bool) (hz : s.slot side ∈ Z) :
    OnSlot s id (fun _ _ => True)
      (hs.single side hz) ⟨s.slot side, hz⟩ where
  agrees := hs.at_slot _
  reads _ := rfl
  carries _ _ _ := trivial

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
