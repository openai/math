module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TuneNear
public import OAI.NumberTheory.Langlands.Witt.FrameResidue
public import OAI.NumberTheory.Langlands.Witt.Laurent.Fil
public import OAI.NumberTheory.Langlands.TeichMul

/-! # The sole obstruction after dividing by a tag

Modulo depth, if a frame entry becomes integral after multiplication by a tag,
it is integral iff the digit at −1 of a Laurent approximant is small.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof

open ArithmeticGeometry.Langlands
open Tags _root_.OAI.NumberTheory.Langlands.Witt

variable {G : Ground} {F : FieldOver G}
local notation "D" => F.osc.Frame
local notation "A" => F.osc.W
local notation "O" => F.osc.ball
local notation "L" => Laurent G.p O
local notation "ι" => algebraMap A D
local notation "J" => F.osc.depth
variable {s t : ℝ} {x y : F.osc.Frame}

variable (F) in
def Whole (s : ℝ) (x : D) : Prop :=
  ∃ b : A, x - ι b ∈ J s

lemma Whole.shift (h : Whole F s y) (e : x - y ∈ J s) : Whole F s x := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,by simpa using add_mem e hb⟩

lemma Whole.shift_iff (e : x - y ∈ J s) : Whole F s x ↔ Whole F s y :=
  ⟨(·.shift (by simpa using neg_mem e)), (·.shift e)⟩

lemma Whole.mono (h : Whole F t x) (le : s ≤ t) : Whole F s x :=
  h.imp fun _ hx => F.osc.depth_anti le hx

lemma Whole.sub (h : Whole F s x) (k : Whole F s y) : Whole F s (x-y) := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,hc⟩ := k
  exact ⟨b-c, by rw [map_sub, sub_sub_sub_comm]; exact sub_mem hb hc⟩

lemma Whole.smul (h : Whole F s x) (a : A) : Whole F s (ι a*x) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨a*b, by rw [map_mul, ← mul_sub]; exact Ideal.mul_mem_left _ _ hb⟩

lemma of_mem (x : L) :
    Frame.of x ∈ J s ↔ ∀ i, ‖x.digit i‖ ≤ Real.exp (-s) := by
  rw [Osc.depth, depth, Frame.of_mem_ideal, Laurent.mem_bracket]
  unfold Deep
  rw [← pRad_log (p := G.p) (Real.exp_pos (-s)), Real.log_exp,neg_div,neg_neg]

lemma whole_of (x : L) :
    Whole F s (Frame.of x) ↔ ∀ i < 0, ‖x.digit i‖ ≤ Real.exp (-s) := by
  change (∃ b : A, Frame.of x - Frame.of (Laurent.of b) ∈ J s) ↔ _
  simp_rw [← map_sub, of_mem (F := F)]
  constructor
  · rintro ⟨b,hb⟩ i hi
    have g : (x - (x - Laurent.of b)).Fil 0 := by simpa using Laurent.fil_of b
    rw [Laurent.fil_sub_iff.mp g i hi]
    exact hb _
  intro h

  obtain ⟨n,hn⟩ := x.exists_fil
  obtain ⟨y,hy⟩ := Laurent.exists_digit (p := G.p)
    (fun i => if i < 0 then x.digit i else 0) ⟨n,fun i hi => by simp [hn i hi]⟩
  obtain ⟨b,hb⟩ : ∃ b, Laurent.of b = x - y :=
    Laurent.fil_zero_iff.mp (Laurent.fil_sub_iff.mpr fun i hi => by rw [hy,ite_eq_left hi])
  refine ⟨b,fun i => ?_⟩
  rw [hb,sub_sub_cancel,hy]
  split
  · exact h _ ‹_›
  · simpa using (Real.exp_pos (-s)).le

lemma Whole.raise (h : Whole F s x) {a : A} (ha : ι a ∈ J t) :
    Whole F (t+s) (ι a*x) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨a*b,?_⟩
  rw [map_mul, ← mul_sub, Osc.depth, depth, add_div]
  exact Frame.mul_mem_ideal ha hb

lemma Whole.of_tag (T : Tag G.p F.K) (x : L)
    (h : Whole F s (ι T.α * Frame.of x))
    (e : ‖x.digit (-1)‖ ≤ Real.exp (-s)) :
    Whole F s (Frame.of x) := by
  obtain ⟨a,ha,hT⟩ := T.deep
  have hTa : ι (T.α - G.p) ∈ J a := by rwa [← Ideal.mem_comap,F.osc.comap_depth]
  have step (n : ℕ) : Whole F (min s (n*a)) (Frame.of x) := by
    induction n with
    | zero =>
      rw [whole_of, Nat.cast_zero, zero_mul]
      exact fun i _ => (x.digit i).property.trans
        (Real.one_le_exp (neg_nonneg.mpr (min_le_right ..)))
    | succ n ih =>
      let b := min s (n.succ*a)
      have le : b ≤ a + min s (n*a) := by
        rw [add_min]
        refine le_min ((min_le_left ..).trans (by linarith)) ((min_le_right ..).trans ?_)
        push_cast; linarith
      have k := (h.mono (min_le_left ..)).sub ((ih.raise hTa).mono le)
      rw [← sub_mul, map_sub, sub_sub_cancel, map_natCast, ← map_natCast Frame.of,
        ← map_mul, whole_of, ← Laurent.pz_one] at k
      rw [whole_of]
      intro i hi
      by_cases ie : i = -1
      · exact ie ▸ e.trans (Real.exp_le_exp.mpr (neg_le_neg (min_le_left ..)))
      specialize k (i+1) (by omega)
      rwa [Laurent.digit_pz_mul, add_sub_cancel_right] at k
  obtain ⟨n,hn⟩ := exists_nat_gt (s/a)
  simpa only [min_eq_left ((div_lt_iff₀ ha).mp hn).le] using step n

variable (F) in
/-- A condition on one divided entry. -/
structure Spot (T : Tag G.p F.K) (s : ℝ) (x : D) (test : Prop) : Prop where
  need : Whole F s x → test
  enough : test → ∀ t, t ≤ s → Whole F t (ι T.α * x) → Whole F t x

lemma spot_of_approx (T : Tag G.p F.K) (y : L) (hy : x - Frame.of y ∈ J s) :
    Spot F T s x (‖y.digit (-1)‖ ≤ Real.exp (-s)) where
  need h := (whole_of y).mp ((Whole.shift_iff hy).mp h) (-1) (by decide)
  enough e _ le h := by
    have hx := F.osc.depth_anti le hy
    refine Whole.shift (Whole.of_tag T _ ?_ (e.trans (Real.exp_le_exp.mpr (neg_le_neg le)))) hx
    refine (Whole.shift_iff ?_).mp h
    rw [← mul_sub]
    exact Ideal.mul_mem_left _ _ hx

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof
