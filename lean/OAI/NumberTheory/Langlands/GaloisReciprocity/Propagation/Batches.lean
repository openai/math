module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Packet
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Stitches
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Alarm.Loom
import Mathlib.Data.Finset.Max
import OAI.Analysis.Langlands.Growth.Tropical

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

/-! # Dealing equal batches -/

section
open Finset
variable {α : Type*} {m : ℕ} [NeZero m]

private theorem deal_aux (s : Finset α) (w : α → ℝ) (hn : ∀ a, 0 ≤ w a)
    {ε : ℝ} (he : 0 ≤ ε) (hw : ∀ a, w a ≤ ε) :
    ∃ f : α → Fin m, ∀ i j, (∑ a ∈ s with f a = i, w a) ≤ (∑ a ∈ s with f a = j, w a) + ε := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨fun _ => 0, fun i j => by simpa⟩
  | insert a s ha ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨i, _, hi⟩ := univ.exists_min_image (fun i => ∑ b ∈ s with f b = i, w b) univ_nonempty
    let g := Function.update f a i
    have eq (j) :
        (∑ b ∈ insert a s with g b = j, w b) =
          (if i = j then w a else 0) + (∑ b ∈ s with f b = j, w b) := by
      simp only [g, sum_filter, sum_insert ha, Function.update_self]
      congr 1
      exact sum_congr rfl fun b hb => by simp [ne_of_mem_of_not_mem hb ha]
    refine ⟨g, fun j k => ?_⟩
    specialize hi k (mem_univ _)
    rw [eq, eq]
    split
    · subst j
      split <;> linarith [hw a]
    · split <;> linarith [hf j k, hn a]

theorem deal [Fintype α] (w : α → ℝ) (hn : ∀ a, 0 ≤ w a)
    {ε : ℝ} (he : 0 ≤ ε) (hw : ∀ a, w a ≤ ε) :
    ∃ f : α → Fin m, ∀ i,
      |(∑ a with f a = i, w a) - (∑ a, w a) / m| ≤ ε := by
  obtain ⟨f, hf⟩ := deal_aux (m := m) univ w hn he hw
  refine ⟨f, fun i => ?_⟩
  let x (j) := ∑ a with f a = j, w a
  have eq : (∑ j, x j) = ∑ a, w a := sum_fiberwise_of_maps_to (by simp) _
  rw [← eq]
  change |x i - avg univ x| ≤ _
  rw [← avg_const (N := m) (x i), abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (avg_cmp he (fun j _ => hf i j)),
    sub_le_iff_le_add'.mpr (avg_cmp he (fun j _ => hf j i))⟩

end

/-! # Covering batches -/

section
open Real WeightMonodromy Incidence

open Finset Function Packets.Height Classical
open scoped Ac

lemma many_of_batches {C : Ac.{0}} [Abel C] [Measured C] {X : C} {ι κ : Type}
    {p : Scale} {A : Layout X ι} {B : Layout X κ} {S}
    (h : Batches (2^24 / p.M) p.err 1 A S B) :
    Many p A S B := by
  obtain ⟨n, t, hn, hd, ht⟩ := h zero_lt_one
  rw [mul_one] at hn
  refine ⟨n, t, hn, hd, fun k => ⟨(ht k).1, ?_⟩⟩
  rw [inf_comm]
  exact (ht k).2

variable {ι κ α : Type} [Fintype κ] [Fintype α]

def fiber (s : Set (ι × κ)) (i : ι) : Finset κ := {j | (i, j) ∈ s}

@[simp] lemma mem_fiber (s : Set (ι × κ)) (i j) : j ∈ fiber s i ↔ (i, j) ∈ s := by simp [fiber]

lemma fiber_compl (s : Set (ι × κ)) (i : ι) : fiber sᶜ i = (fiber s i)ᶜ := by ext; simp

variable [Fintype ι]

private lemma split_sup {L : Type} [SemilatticeSup L] [OrderBot L]
    (s : Set (ι × κ)) (E : ι → κ → L) :
    s.toFinset.sup (uncurry E) = univ.sup fun i => (fiber s i).sup (E i) := by
  apply eq_of_forall_ge_iff
  intro y
  simp [Prod.forall, uncurry]

private lemma dealt {δ m : ℝ} {w : κ → ℝ} (h : Light δ m w) (p : Scale) :
    ∃ f : κ → Fin p.M, ∀ k, |(∑ j with f j = k, w j) - m / p.M| ≤ 2 * δ * m := by
  have pos := mul_nonneg h.error_nonneg h.pos.le
  obtain ⟨f, hf⟩ := deal (m := p.M) w h.nonneg pos h.small
  refine ⟨f, fun k => (abs_sub_le ..).trans ((add_le_add (hf k) ?_).trans
    (le_of_eq (show δ*m + δ*m = 2*δ*m by ring)))⟩
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p.M)]
  exact (div_le_self (abs_nonneg _) p.m).trans h.total

variable {C : Ac.{0}} [Abel C] [Measured C] {X : C}
variable {ε δ : ℝ} {m : ι → ℝ} {w : ι → κ → ℝ} {v : ι → α → ℝ}

theorem cover {p : Scale} {Ω : Type} {x y : Set Ω}
    {M : Mixer Ω ((len C).sb (X := X)) m ε}
    {E : ι → κ → Sb X} {F : ι → α → Sb X}
    (he : M.Compatible x E w) (hf : M.Compatible y F v) (hd : Disjoint x y)
    (hw : ∀ i, Light δ (m i) (w i)) (hv : ∀ i, Light δ (m i) (v i))
    {A : Layout X (ι × κ)} {B : Layout X (ι × α)}
    (hA : Settled A (uncurry E) ε) (hB : Settled B (uncurry F) ε)

    {S : Set (ι × κ)} {η : ℝ} (hn : 0 ≤ η)
    (hs : ∀ i, |(fiber S i).sum (w i) - m i / p.M| ≤ η * m i)
    (herr : 31*ε + (η + 3*δ) * ∑ i, m i ≤ p.err) :
    Cover p A S B := by
  have pos (i) : 0 ≤ (η + 3*δ) * m i :=
    mul_nonneg (add_nonneg hn (mul_nonneg (by norm_num) (hw i).error_nonneg)) (hw i).pos.le
  have aux (s : Set (ι × κ)) (t : Set (ι × α))
      (h : ∀ i, (fiber s i).sum (w i) + (fiber t i).sum (v i) ≤ m i + (η + 3*δ)*m i) :
      rk (part A s ⊓ part B t) ≤ p.err := by
    apply (hA.intersection hB s t).trans
    rw [split_sup, split_sup]
    apply (add_le_add (he.intersection (len C).isRank hf hd _ _ pos h) le_rfl).trans
    rw [← mul_sum]
    linarith only [herr]
  choose f h using fun i => dealt (hv i) p
  refine ⟨uncurry f, fun k => ?_⟩
  let t := (uncurry f) ⁻¹' {k}
  have ht (i) : |(fiber t i).sum (v i) - m i / p.M| ≤ 2*δ*m i := by
    rw [show fiber t i = univ.filter (f i · = k) from by ext; simp [t]]
    exact h i k
  constructor
  · apply aux S tᶜ
    intro i
    rw [fiber_compl]
    linear_combination (abs_le.mp (hs i)).2 + (abs_le.mp (ht i)).1 +
      (abs_le.mp (hv i).total).2 + sum_add_sum_compl (fiber t i) (v i)

  · rw [inf_comm]
    apply aux Sᶜ t
    intro i
    rw [fiber_compl]
    linear_combination (abs_le.mp (hs i)).1 + (abs_le.mp (ht i)).2 +
      (abs_le.mp (hw i).total).2 + sum_add_sum_compl (fiber S i) (w i)

end

/-! # Batch certificates -/

section
open Real WeightMonodromy Incidence Finset Function
open scoped Ac

namespace Alarm.Loom
variable {a : Alarm} {D : Ac.{0}} [Abel D] [Measured D] {X : D} (r : a.Loom X)
variable (i : a.N)

lemma share (z) :
    (fiber (r.test i) z).sum (r.w i i z) =
    r.rowWeight i z * ((r.P.factor (a.Q i).toSide (a.U i).toSide / a.span) * mass r.u) := by
  classical
  have c := r.conn i i
  rw [← place_mass r.u, ← show (a.U i).horiz = a.span from a.high_horiz i]
  rw [Packets.Height.mass, mul_sum, mul_sum, ← sum_fiberwise_of_maps_to
    (g := fun h => r.tag i i (z, h)) (t := places r.u)
      (fun h hh => (mem_fiber (r.test i) z h).mp hh)]
  refine sum_congr rfl fun q hq => ?_
  have log : Real.log q.q ∈ Set.Icc a.d.t (a.d.t + a.step) := by
    rw [q.q_rat]
    have h := ((a.d.mem_spikes _ _).mp (r.sample.spikes ((mem_places _ _).mp hq))).1
    exact ⟨h.1, h.2.trans (add_le_add le_rfl a.narrow)⟩
  refine Eq.trans ?_ (c.low_full (r.ticket i i) r.screen (fun _ => mem_univ _)
    z q (by constructor <;> linarith only [log.1, log.2, a.step_le, a.tLarge])
    (Schedule.carries _ _ (c.lowGood.pin_mem z) log))
  refine sum_congr ?_ (fun _ _ => rfl)
  ext
  simp only [mem_filter, mem_fiber, mem_univ, true_and]
  exact ⟨And.right, fun he => ⟨by unfold test; rw [Set.mem_preimage, he]; exact hq, he⟩⟩

lemma test_share (z) :
    |(fiber (r.test i) z).sum (r.w i i z) - r.rowWeight i z / a.p.M| ≤
      a.p.e 6000 * r.rowWeight i z := by
  have c := r.conn i i
  have pos : 0 ≤ r.rowWeight i z := (c.lowGood.lowMass_pos r.regular.vol_pos _).le
  rw [r.share, div_eq_mul_inv, mul_assoc, div_eq_mul_inv, ← mul_sub, abs_mul,
    abs_of_nonneg pos, mul_comm _ (r.rowWeight i z)]
  apply mul_le_mul_of_nonneg_left _ pos
  refine (abs_sub_le ..).trans ((add_le_add le_rfl r.sample.trimmed).trans ?_)
  have nn := mul_nonneg (inv_pos.mpr a.span_pos).le (mass_nn r.u)
  rw [← sub_one_mul, abs_mul, abs_of_nonneg nn]
  tropical [r.sample.few, nn, c.trimErr r.regular.toGood, r.tiny, a.p.large, a.p.m]

lemma covering : ∃ j, Cover a.p (r.edge i i) (r.test i) (r.edge i j) := by
  obtain ⟨j, hij⟩ := a.spare i
  have c := r.conn i i
  have d := r.conn i j
  obtain ⟨M, hm⟩ := r.law.mixer_low c.low
  refine ⟨j, cover (hm c.high c.cut) (hm d.high d.cut) (a.high_disj hij)
    (c.light r.regular r.full) (d.light r.regular r.full)
    (r.pres i i).settled (r.pres i j).settled (a.p.pos_e 6000).le (r.test_share i) ?_⟩
  rw [c.lowGood.sum_lowMass, r.vol]
  tropical [r.tiny, a.p.large]

open Packets.Height

lemma many : ∃ j, Many a.p (r.edge i i) (r.test i) (r.edge j i) := by
  obtain ⟨j, hij⟩ := a.spare i
  have c := r.strong i i
  have d := r.strong j i
  obtain ⟨M, hm⟩ := r.law.mixer_high c.high r.full
  refine ⟨j, many_of_batches ?_⟩
  let f (k : a.N) (e : (a.Q k).Vert × (a.U i).Vert) := (e.2, a.group k e.1)
  let s := r.key i i ⁻¹' (places r.u : Set _)
  change Batches _ _ _ _ (f i ⁻¹' s) _
  apply Batches.unmap (g := f j)
  refine batches_of_compatible
    (hm c.low c.cut c.back c.strong _ c.coh)
    (hm d.low d.cut d.back d.strong _ d.coh)
    (a.low_disj hij)
    (c.light_high r.regular r.full) (d.light_high r.regular r.full)
    ((r.pres i i).settled.map _ ?_) ((r.pres j i).settled.map _ ?_)
    (by tropical [a.p.m]) ?_ ?_
  · exact fun e => le_groupSup (a.group i) (fun z => r.cells i i z e.2) e.1
  · exact fun e => le_groupSup (a.group j) (fun z => r.cells j i z e.2) e.1
  · intro h s hs
    apply (c.group_mass (r.ticket i i) r.regular.toRanged (places r.u) h s hs).trans
    rw [place_mass]
    change _ * (exp (a.low i).I.hi / (a.low i).vert * _) ≤ _
    tropical [c.highGood.highMass_pos r.regular.vol_pos h, a.low_exp i, a.low_vert i,
      a.step_pos, r.sample.few, a.p.m, mass_nn r.u]
  · rw [c.highGood.sum_highMass, r.vol]
    tropical [r.tiny, a.p.large]

def packet : Packet a.p a.marks X where
  low := r.low
  high := r.high
  edge := r.edge
  test := r.test
  low_ok j := (r.lo j).defect.trans r.margin
  high_ok i := (r.hi i).defect.trans r.margin
  edge_ok j i := (r.pres j i).defect.trans r.margin
  left := r.left
  right := r.right
  cover := r.covering
  many := r.many
  test_size := r.test_size
  flash := r.flash
  dull_avg := r.dull_avg

end Alarm.Loom

end
