module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.JetRank
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Drawer.Envelope

/-!
# The windows computing jet rank

At an arbitrary maximum width W, use a single array, a single ray box,
with killed length close to W times target rank.
We show that this recovers each smaller window, to length error,
even if we insist on recovering by the divisibility transition.
This is an approximation criterion in length semantics, including
a strict-profile bound on lowered windows.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Ray

open Geometry.Langlands Probability.Langlands

open PressureRoots Duration Filter

section

variable {L : Type*} [Lattice L] [Ranked L] [BT L]
  (o x : L)

def killed (w : ℝ) : L := x ⊓ shift o w

def lower (c : ℝ) : L := shift x (-c) ⊔ o

/-- A window w (lowered from W). -/
def portion (W w : ℝ) : L := lower o (killed o x W) (W - w)

variable {o x} {W v w : ℝ}

lemma portion_window (ho : o ≤ x) (hw : 0 ≤ w) (h : w ≤ W) :
    o ≤ portion o x W w ∧ portion o x W w ≤ killed o x w := by
  refine ⟨le_sup_right,sup_le (le_inf ?_ ?_) (le_inf ho (le_shift o hw))⟩
  · exact (shift_le _ (by linarith)).trans inf_le_left
  · rw [shift_le_iff, shift_shift, show w + -(-(W-w)) = W by ring]
    exact inf_le_right

lemma lower_portion (h : w ≤ v) :
    lower o (portion o x W v) (v-w) = portion o x W w := by
  simp only [portion, lower, shift_sup]
  rw [shift_shift,sup_assoc,sup_eq_right.mpr (shift_le o (by linarith))]
  ring_nf

private lemma gap_killed (ho : o ≤ x) (hw : 0 ≤ w) :
    gap (killed o x w) o = gap x o - gap x (shift o w) := by
  rw [gap_eq, gap_eq x o, sup_eq_left.mpr ho, sup_eq_left.mpr
    (show o ≤ killed o x w from le_inf ho (le_shift _ hw))]
  unfold killed gap
  ring

private lemma gap_lower (ho : o ≤ x) (hw : 0 ≤ w) :
    gap (lower o x w) o = gap x o - gap (killed o x w) o := by
  rw [gap_killed ho hw, sub_sub_cancel, lower, Duration.gap_sup,
    sup_idem, gap_self, add_zero, gap_shift_left, neg_neg]

lemma gap_portion (ho : o ≤ x) (hw : 0 ≤ w) (h : w ≤ W) :
    gap (portion o x W w) o =
      gap (killed o x W) o - gap (killed o x (W-w)) o := by
  have hk : o ≤ killed o x W := le_inf ho (le_shift o (hw.trans h))
  rw [portion, gap_lower hk (sub_nonneg.mpr h)]
  unfold killed
  rw [inf_assoc, inf_eq_right.mpr
    (show shift o (W-w) ≤ shift o W from shift_mono_right _ (by linarith))]

private lemma profit_portion (ho : o ≤ x) (h : w + 1 ≤ W) :
    profit (portion o x W w) o ≤ gap (killed o x 1) o := by
  have le : portion o x W w ≤ lower o x 1 :=
    sup_le_sup (shift_mono inf_le_left (by linarith)) le_rfl
  refine (profit_mono le o).trans ((profit_sup ..).trans ?_)
  rw [profit_zero le_rfl, add_zero, gap_killed ho zero_le_one]
  have t := profit_shift x o (-1) 0
  rw [shift_zero, zero_sub, neg_neg] at t
  rw [t]
  have e := (callSecants_callPayoff (integrable_displacement o x) zero_lt_one).2
  rw [callPayoff_displacement, callPayoff_displacement, shift_zero] at e
  linarith

end

variable {I : Type} {X : I → Type}
  {Ω : Type*} [MeasurableSpace Ω]
  {L : I → Type*} [∀ i, Lattice (L i)] [∀ i, Ranked (L i)] [∀ i, BT (L i)]

open PressureRoots.Drawer

variable (D : Drawer X L) (A : Assay X Ω)

abbrev kills (f : Price X) (a : Sample X) (w : ℝ) : ∀ i, L i :=
  fun i => killed (D.o i) (D.deposit f a i) w

def takeLength (f : Price X) (a : Sample X) (w : ℝ) : I → ℝ :=
  toll A (kills D f a w) D.o

lemma takeLength_eq {f : Price X} {a w} (hw : 0 ≤ w) (i) :
    takeLength D A f a w i =
      toll A (D.deposit f a) D.o i - toll A (D.deposit (fun x => f x - w) a) D.o i := by
  have h : D.deposit (fun x => f x - w) a i = lower (D.o i) (D.deposit f a i) w := by
    refine eq_of_forall_ge_iff fun y => ?_
    rw [lower, sup_le_iff, shift_le_iff, neg_neg]
    simp only [deposit, choosePile_le]
    simp only [le_shift_iff, shift_shift, ← sub_eq_add_neg]
    exact ⟨fun ⟨ho,hs⟩ => ⟨⟨(shift_le _ (neg_nonpos.mpr hw)).trans ho,hs⟩,ho⟩,
      fun ⟨⟨_,hs⟩,ho⟩ => ⟨ho,hs⟩⟩
  rw [takeLength, toll, toll, toll, h, gap_lower (D.le_deposit ..) hw, ← sub_div, sub_sub_cancel]

open scoped Topology

variable {D A} {r : I → Reading Ω} {U : UFrame I}
  {b : Ray X} {s j : ℝ}

local notation "P" => A.pressure U.f r
local notation "ρ" => b.jetRank P j
local notation "Arr" => A.arrays U.f

/-- Input: valid length accounting, local pressure regular,
numeric jet rate, adequate setback. -/
structure JetTest (U : UFrame I) (b : Ray X) (D : Drawer X L)
    (A : Assay X Ω) (r : I → Reading Ω) (s j : ℝ) : Prop where
  sound : A.Sound U.f
  records : D.Records A r
  regular : ∀ f : Price X, Cheap U f → A.Regular U.f r f
  law : b.JetLaw U (A.pressure U.f r)
  start : b.Start s
  pos : 0 < j

namespace JetTest

variable (h : JetTest U b D A r s j)
include h

private lemma closed {f : Price X} (hf : b.Within U s j f) {w ε} (hw : 0 < w) (he : 0 < ε) :
    ∀ᶠ a : Arr in atTop, ∀ᶠ i in U.f,
      |takeLength D A f a w i - w * capRate P f w| < ε := by
  filter_upwards [close_price h.records (h.regular _ hf.cheap) _ (half_pos he),
    close_price h.records (h.regular _ (hf.cheap.sub w)) _ (half_pos he)] with a ha ha'
  filter_upwards [ha,ha'] with i hi hi'
  rw [takeLength_eq D A hw.le, capRate, mul_div_cancel₀ _ hw.ne']
  rw [abs_lt] at hi hi' ⊢
  constructor <;> linarith

lemma through {f : Price X} (hf : b.Within U s j f) (a : Arr) {w ε} (hw : 0 ≤ w) (he : 0 < ε) :
    ∀ᶠ i in U.f, takeLength D A f a w i < w * ρ + ε := by
  rcases hw.eq_or_lt with rfl | hw
  · exact .of_forall fun i => by
      simpa [takeLength, toll, kills, killed,
        inf_eq_right.mpr (D.le_deposit f a i)] using he
  have := h.sound.directed
  obtain ⟨a',ge,cl⟩ := ((eventually_ge_atTop a).and (h.closed hf hw he)).exists
  filter_upwards [cl] with i hi
  have mono : takeLength D A f a w i ≤ takeLength D A f a' w i :=
    div_le_div_of_nonneg_right
      (gap_mono_left (inf_le_inf (deposit_mono ge i) le_rfl) _) (h.sound.unit_pos i).le
  have bd := (h.law.at_rank h.pos).caps h.start hf w hw
  linarith [(abs_lt.mp hi).2, mul_le_mul_of_nonneg_left bd hw.le]

/-- Through a finite width: recover the windows to error ε from
one box offer on one array. Optional alternative using any pin
has an extra hypothesis on secants. -/
lemma recover {W ε : ℝ} (hW : 0 < W) (he : 0 < ε)
    (pin : Bool)
    (hp : pin = false ∨ Tendsto
      (fun t => secant (b.curve P (s+t) pin) (t*j) W) atTop (𝓝 ρ)) :
    ∃ (t : ℝ) (_ : 0 < t) (a : Arr), ∀ w ∈ Set.Icc 0 W,
      let f := b.offer (s+t) pin (t*j)
      let y : ∀ i, L i := fun i => portion (D.o i) (D.deposit f a i) W w
      (∀ᶠ i in U.f, |toll A y D.o i - w * ρ| < ε) ∧
      ∀ (g : Price X), b.Within U s j g → ∀ (c : Arr),
        ∀ᶠ i in U.f, toll A (kills D g c w) y i < ε := by
  have lim : Tendsto (fun t => W * capRate P (b.offer (s+t) pin (t*j)) W)
      atTop (𝓝 (W * ρ)) := by
    simp only [← h.law.cap _ _ _ hW]
    apply Tendsto.const_mul
    rcases hp with rfl | h'
    · exact (h.law.at_rank h.pos).limit h.start W hW
    · exact h'
  have e4 : 0 < ε/4 := by positivity
  obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop 0).and (lim.eventually
    (lt_mem_nhds (sub_lt_self _ e4)))).exists
  let f := b.offer (s+t) pin (t*j)
  have hf : b.Within U s j f := within_offer ht pin
  have := h.sound.directed
  obtain ⟨a,ha⟩ := (h.closed hf hW e4).exists
  refine ⟨t,ht,a,?_⟩
  rintro w ⟨hw,wW⟩
  let y : ∀ i, L i := fun i => portion (D.o i) (D.deposit f a i) W w
  have win i : D.o i ≤ y i ∧ y i ≤ kills D f a w i :=
    portion_window (D.le_deposit ..) hw wW
  have price : ∀ᶠ i in U.f, w * ρ - ε*3/4 < toll A y D.o i := by
    filter_upwards [ha,h.through hf a (sub_nonneg.mpr wW) e4] with i hi hi'
    have eq : toll A y D.o i = takeLength D A f a W i - takeLength D A f a (W-w) i := by
      simp only [takeLength, toll, y, kills]
      rw [gap_portion (D.le_deposit ..) hw wW, sub_div]
    change _ < W * capRate P f W at ht'
    linarith [(abs_lt.mp hi).1]
  constructor
  · filter_upwards [price,h.through hf a hw he] with i hi hi'
    have le : toll A y D.o i ≤ takeLength D A f a w i :=
      div_le_div_of_nonneg_right (gap_mono_left (win i).2 _) (h.sound.unit_pos i).le
    change |toll A y D.o i - _| < ε
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  intro g hg c
  obtain ⟨d,ad,cd⟩ := ((eventually_ge_atTop a).and (eventually_ge_atTop c)).exists
  let p := fun x => max (f x) (g x)
  filter_upwards [price,h.through (hf.max hg) d hw e4] with i hi hi'
  let z := kills D p d w
  have big (q) (qp : q ≤ p) (r : Arr) (rd : r ≤ d) : kills D q r w i ≤ z i := by
    have le : D.deposit q d i ≤ D.deposit p d i :=
      pile_mono _ (fun _ _ => sup_le_sup (shift_mono_right _ (qp _)) le_rfl)
    exact inf_le_inf ((deposit_mono rd i).trans le) le_rfl
  have yz : y i ≤ z i := (win i).2.trans (big f (fun _ => le_max_left ..) a ad)
  have eq : toll A z y i = takeLength D A p d w i - toll A y D.o i := by
    change gap (z i) _ / _ = gap (z i) _ / _ - gap _ _ / _
    rw [← sub_div, gap_eq, gap_eq, gap_eq, sup_eq_left.mpr yz,
      sup_eq_left.mpr ((win i).1.trans yz), sup_eq_left.mpr (win i).1]
    ring
  have le : toll A (kills D g c w) y i ≤ toll A z y i :=
    div_le_div_of_nonneg_right
      (gap_mono_left (big g (fun _ => le_max_right ..) c cd) _) (h.sound.unit_pos i).le
  change takeLength D A p d w i < _ at hi'
  exact le.trans_lt (by linarith)

/-- Moderation test for the lowered windows, even uniformly in window size. -/
lemma profile {f : Price X} (hf : b.Within U s j f) (a : Arr) {ε} (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ W w, w + 1 ≤ W →
      (Langlands.displacement (D.o i) (portion (D.o i) (D.deposit f a i) W w)).real (Set.Ioi 0)
        / A.unit i < b.simplex j + ε := by
  filter_upwards [h.through hf a zero_le_one he] with i hi W w hW
  have t : takeLength D A f a 1 i < b.simplex j + ε := by
    linarith [(h.law.at_rank h.pos).upper]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (profit_portion (D.le_deposit ..) hW) (h.sound.unit_pos i).le) t

end JetTest
end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Ray
