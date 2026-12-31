module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Canal
public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Yew

/-!
# Concentric chord certificate at sites

A single-chord criterion. Fees A and B at depths r and t; fee C at
intermediate depth. Require that whenever C isn't already covered,
a center can be found such that C is covered even by the convex
combination of A and B, at any two variations about this center to
respective depths. Also A doesn't drop on such variations at its own depth.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {X : Type*}

def near (s : Spire l) (sat : X → s.q.Pair) (held : X → X → Prop) (x : X)
    (b : s.q.String false) (d : ℝ) (y : X) : Prop :=
  held x y ∧ (sat x).label = (sat y).label ∧
    (0 < d → s.q.Contact s.w d b ((sat y).string false))

def mid (u r t : ℝ) : ℝ := (1-u)*r + u*t

def Mast (s : Spire l) (sat : X → s.q.Pair) (held : X → X → Prop)
    (r t u : ℝ) (A B C : X → ℝ) : Prop :=
  ∀ x, max (A x) (B x) < C x →
    ∃ b, s.q.Contact s.w (mid u r t) b ((sat x).string false) ∧
      (∀ y, near s sat held x b r y → A x ≤ A y) ∧
      ∀ y z, near s sat held x b r y → near s sat held x b t z →
        C x ≤ mid u (A y) (B z)

variable {s : Spire l} {sat : X → s.q.Pair} {held : X → X → Prop}

lemma between {r t u : ℝ} (rt : r < t) (hu : u ∈ Set.Ioo 0 1) :
    r < mid u r t ∧ mid u r t < t := by
  unfold mid
  constructor
  · linarith [mul_pos hu.1 (sub_pos.mpr rt)]
  · linarith [mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr rt)]

lemma Canal.mast {base active j T fee}
    (h : Canal s sat held base active j T fee)
    {r t u a : ℝ} (hr : 0 ≤ r) (rt : r < t) (ht : t ≤ T) (hu : u ∈ Set.Ioo 0 1)
    (ha : 0 ≤ a) :
    Mast s sat held r t u (fee r) (fun x => fee t x - a)
      (fun x => fee (mid u r t) x - u*a) := by
  intro x hx
  dsimp only at hx ⊢
  obtain ⟨l,r'⟩ := between rt hu
  have hm : mid u r t ∈ Set.Ioc 0 T := ⟨hr.trans_lt l,r'.le.trans ht⟩
  have hit : active (mid u r t) x := by
    by_contra h0
    have eq : fee (mid u r t) x = base x := by
      rw [h.formula _ ⟨hm.1.le,hm.2⟩, ite_eq_right h0, add_zero]
    exact not_lt_of_ge (h.low ⟨hr,rt.le.trans ht⟩ x)
      ((max_lt_iff.mp hx).1.trans_le (by rw [eq]; exact sub_le_self _ (mul_nonneg hu.1.le ha)))
  obtain ⟨b,hb,hne⟩ := h.axis _ hm x hit
  have read {d} {w} (hd : d ∈ Set.Icc 0 T) (hw : near s sat held x b d w) :
      fee d w = base x + j*d := by
    rw [h.formula d hd, h.fixed x w hw.1]
    rcases hd.1.eq_or_lt with h0|h0
    · rw [← h0, mul_zero, ite_self]
    · rw [ite_eq_left (hne d ⟨h0,hd.2⟩ w hw.1 hw.2.1 (hw.2.2 h0))]
  refine ⟨b,hb,?_,fun y z hy hz => ?_⟩
  · intro y hy
    rw [read ⟨hr,rt.le.trans ht⟩ hy]
    exact h.high ⟨hr,rt.le.trans ht⟩ _
  rw [read ⟨hr,rt.le.trans ht⟩ hy, read ⟨hr.trans rt.le,ht⟩ hz,
    h.formula _ ⟨hm.1.le,hm.2⟩, ite_eq_left hit]
  unfold mid
  exact le_of_eq (by ring)

open Worth Custodian

variable {side : Bool} {a : Mask S} {f : s.q.Pair → ℝ}

lemma yew_low (hf : 0 ≤ f) (r u : ℝ) (x : s.Pair) :
    u ≤ yew s side a f r u x := by
  unfold yew
  apply le_add_of_nonneg_left
  split
  · exact hf _
  · exact le_rfl

lemma yew_small (hf : SmallFee f) (r) {u} (hu : 0 ≤ u) :
    SmallFee (yew s side a f r u) := by
  obtain ⟨c,hc,hfc⟩ := hf.bound
  refine ⟨fun _ => hu.trans (yew_low hf.nonneg ..), c+u,add_nonneg hc hu,?_⟩
  intro x
  unfold yew
  apply add_le_add (b := c) _ le_rfl
  split
  · exact hfc _
  · exact hc

lemma mid_max (a b : ℝ) {w : ℝ} (hw : w ∈ Set.Icc 0 1) :
    mid w a b ≤ max a b :=
  calc
    _ ≤ mid w (max a b) (max a b) := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr hw.2))
      (mul_le_mul_of_nonneg_left (le_max_right ..) hw.1)
    _ = _ := by unfold mid; ring

lemma yew_mast (hf : 0 ≤ f) {r t u} (hr : 0 ≤ r) (rt : r < t) (hu : u ∈ Set.Ioo 0 1) (v w) :
    Mast s (atSide (!side)) (fun x y => atSide side x = atSide side y)
      r t u (yew s side a f r v) (yew s side a f t w)
      (yew s side a f (mid u r t) (mid u v w)) := by
  intro x hx
  have hm := hr.trans_lt (between rt hu).1
  have act : ∃ g ∈ a, x.1.Link x.2 s.w (mid u r t) g := by
    by_contra hh
    apply (not_le_of_gt hx)
    rw [yew, ite_eq_right (not_or.mpr ⟨hm.not_ge,hh⟩), zero_add]
    exact (mid_max _ _ ⟨hu.1.le,hu.2.le⟩).trans (max_le_max (yew_low hf ..) (yew_low hf ..))
  rw [yew.eq_def (t := mid u r t), ite_eq_left (Or.inr act)]
  obtain ⟨g,hg,hl,_,hc⟩ := act
  refine ⟨(atSide side x).string false, ?_, ?_⟩
  · cases side
    · exact hc
    · exact Tags.String.Contact.symm hc
  have read (d) (y) (h : near s (atSide (!side)) (fun x y => atSide side x = atSide side y)
      x ((atSide side x).string false) d y) (u) :
      yew s side a f d u y = f (atSide side x) + u := by
    rw [h.1, yew, ite_eq_left]
    · exact rfl
    · refine or_iff_not_imp_left.mpr fun hd => ⟨g,hg,?_⟩
      obtain ⟨he,he',hy⟩ := h
      have near := hy (lt_of_not_ge hd)
      cases side
      · change x.1 = y.1 at he
        change x.2.label = y.2.label at he'
        exact ⟨by rw [← he, ← he']; exact hl, rfl, by rw [← he]; exact near⟩
      · change x.2 = y.2 at he
        change x.1.label = y.1.label at he'
        exact ⟨by rw [← he, ← he']; exact hl, rfl, by rw [← he]; exact Tags.String.Contact.symm near⟩
  refine ⟨?_,fun y z hy hz => ?_⟩
  · intro y hy
    rw [read _ _ hy, yew]
    apply add_le_add _ le_rfl
    split
    · exact le_rfl
    · exact hf _
  rw [read _ _ hy, read _ _ hz]
  unfold atSide mid
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
