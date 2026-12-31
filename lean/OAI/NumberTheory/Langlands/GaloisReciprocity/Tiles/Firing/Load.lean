module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pressure
public import OAI.NumberTheory.Langlands.FinLaw.Map
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.GhostOps
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Pressure engine: cheapening and plan

The sampling plan must be internal (so we can choose internal responses).
The input hypotheses do not have to mention specific feasible approximants;
we show *after* setting up the machine that its internal attempts do the job.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing

open Analysis.Langlands

open Logic.Langlands.Pulse Real
open scoped BigOperators

variable [Scope] [Clock]

lemma cap_pos [Tick] : 0 < cap := one_pos.trans_le cap_ge

/-- Sample-error dial. -/
def dial [Tick] := cap⁻¹ ^ 4

section

variable [Tick] {L : Mill} {s : Side} {b : Band} {A : Alphabet}

def rented (y : (L.slot s b).Flag A) : Prop :=
  y.InRange (-cap) cap ∧
  (L.fee s b).toll cap y ≤ ↑(2*cap * (grep fuel * b.vol s) : ℝ)

def shave (x : (L.slot s b).Flag A) : (L.slot s b).Flag A :=
  Classical.epsilon fun y => rented y ∧
    ∀ z, rented z → dist x y ≤ dist x z + cap⁻¹

lemma shave_spec (x : (L.slot s b).Flag A) {y : (L.slot s b).Flag A} (h : rented y) :
    rented (shave x) ∧ dist x (shave x) ≤ dist x y + cap⁻¹ := by
  have : ∃ u, rented u ∧ ∀ z, rented z → dist x u ≤ dist x z + cap⁻¹ := by
    let R : Set ((L.slot s b).Flag A) := {w | rented w}
    have rn : R.Nonempty := ⟨y,h⟩
    obtain ⟨u, hu, d⟩ := (Metric.infDist_lt_iff (x := x) rn).mp
      (lt_add_of_pos_right _ (inv_pos.mpr cap_pos))
    exact ⟨u, hu, fun z hz => d.le.trans
      (by gcongr; exact Metric.infDist_le_dist_of_mem hz)⟩
  exact ⟨(Classical.epsilon_spec this).1, (Classical.epsilon_spec this).2 _ h⟩

end

lemma fuel_pos : Often (0 < grep fuel) := by
  have : 0 < glim (grep fuel) := by rw [glim_grep]; exact flush.pos
  pulse [this] with h
  exact h

lemma cap_err : Negligible base (glim cap⁻¹) := by
  rw [glim_inv, glim_cap, negligible_inv rich.pos.ne']
  exact between.not_moderate

lemma shave_ok {L : ∀ [Tick], Mill} {s : ∀ [Tick], Side} {b : ∀ [Tick], Band}
    {A : ∀ [Tick], Alphabet} {x : ∀ [Tick], (L.slot s b).Flag A}
    (hb : Bench L s b) (hx : Cheap x) :
    Often (rented (shave x)) ∧ Hazy x (shave x) := by
  obtain ⟨y, xy, fit, C, m, h⟩ := hx.serves
  have low : glim C ≤ glim (grep fuel) := by
    rw [glim_grep]
    by_contra! high
    exact credit.not_moderate (m.of_le flush.pos.le high.le)
  unfold Fits at fit
  have hy : Often (rented y) := by
    pulse [h, low, fit, fuel_pos, hb.good] with h lo f fp g
    refine ⟨f, h.trans (EReal.coe_le_coe ?_)⟩
    have p := g.vol_pos s
    calc
      _ ≤ grep fuel * b.vol s := by gcongr
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith [cap_ge])
  constructor
  · pulse [hy] with h; exact (shave_spec x h).1
  · refine hazy_iff.mpr (((hazy_iff.mp xy).add cap_err).mono (leO_of_abs_le ?_))
    pulse [hy] with h
    rw [abs_of_nonneg dist_nonneg]
    exact (shave_spec x h).2.trans (le_abs_self _)

section

variable [Tick] {L : Mill} {A : Alphabet} (r : Recipe L A)

/-- Shaved-input plan with uniform choices of duplicate band and mode. -/
def plan : L.F.Plan A where
  side := r.side
  M := cap
  ι := r.groups
  m _ := r.m
  Ω _ := Bool × r.modes
  law _ := FinLaw.unif _
  cell i a := (r.band (i,a.1)).shape L.D r.side
  input i a := shave (r.x ((i,a.1),a.2))
  rent i a := grep fuel * (r.band (i,a.1)).vol r.side

lemma c_eq : (plan r).c = r.mass := by
  change (∑ _i : r.groups, r.m) = Fintype.card r.groups * r.m
  simp

instance : Nonempty (plan r).Draw :=
  ⟨⟨fun _ => Classical.ofNonempty (α := Bool × r.modes), ⊥⟩⟩

/-- Board success with either allowed factor. -/
def pass (d : (plan r).Draw) : Prop :=
  ∃ f, 0 ≤ f ∧ f ≤ 3 ∧ d.Good dial f

def start : (plan r).Draw := Classical.epsilon (pass r)

/-- Canonical response. -/
def answer (L : Mill) : Bot L := fun r => (start r).y

end

section
omit [Scope] [Clock]

variable {L : Mill} {A : Alphabet} (r : Recipe L A)

/-- Finite geometric hypotheses. -/
structure Law : Prop where
  works : L.Works
  good : r.Good
  regular (i) : ((r.band i).shape L.D r.side).Regular
  band (i) : (r.band i).Good

lemma N_ge : 1 ≤ r.N := Nat.one_le_cast.mpr Fintype.card_pos

lemma N_pos : 0 < r.N := one_pos.trans_le (N_ge r)

lemma crest_ge (i) : (r.band i).other r.side ≤ r.crest :=
  Finset.le_sup' (fun i => (r.band i).other r.side) (Finset.mem_univ _)

namespace Law

variable {r} (h : Law r)
include h

lemma mpos : 0 < r.m := by
  let i : r.row := Classical.ofNonempty
  rw [← h.good.mass i]
  exact (h.band i).mp

lemma mass_ge : r.m ≤ r.mass := le_mul_of_one_le_left h.mpos.le (N_ge r)

lemma mass_pos : 0 < r.mass := h.mpos.trans_le h.mass_ge

lemma mass (i) : ((r.band i).shape L.D r.side).mass = r.m :=
  (h.works.law.mass (h.band i) _).trans (h.good.mass i)

lemma crest_pos : 0 < r.crest :=
  ((h.band Classical.ofNonempty).other_pos r.side).trans_le (crest_ge r _)

end Law
end

lemma valid_of [Tick] {L : Mill} {A : Alphabet} {r : Recipe L A} (h : Law r)
    (many : cap^16 ≤ r.N) (big : 1 < cap) (rent : ∀ i, rented (shave (r.x i))) :
    (plan r).Valid dial where
  pos := pow_pos (inv_pos.mpr cap_pos) _
  lt := pow_lt_one₀ (inv_pos.mpr cap_pos).le (inv_lt_one_of_one_lt₀ big) (by decide)
  radius := cap_pos
  mass_pos := by rw [c_eq]; exact h.mass_pos
  small i := by
    rw [c_eq]
    unfold dial
    rw [← pow_mul, inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos cap_pos _)]
    change r.m * cap^16 ≤ r.N * r.m
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right many h.mpos.le
  side i a := rfl
  reg i a := h.regular _
  mass i a := h.mass _
  apart {i j} hij a b :=
    have ne : (i,a.1) ≠ (j,b.1) := fun e => hij (congrArg Prod.fst e)
    Band.apart (h.good.disj ne) ..
  range i a := (rent ((i,a.1),a.2)).1
  toll i a := (rent ((i,a.1),a.2)).2

variable {L : ∀ [Tick], Mill} {A : ∀ [Tick], Alphabet}
variable {r : ∀ [Tick], Recipe L A}

structure Setup (r : ∀ [Tick], Recipe L A) : Prop extends Recipe.Ready r where
  works : Often L.Works

namespace Setup

variable (h : Setup r)
include h

lemma law : Often (Law r) := by
  have g : Often (∀ i, (r.band i).Good) := often_forall.mpr fun i => (h.bench i).good
  have f : Often (∀ i, ((r.band i).shape L.D r.side).Regular) :=
    often_forall.mpr fun i => (h.bench i).reg
  pulse [h.works, h.good, f, g] with w r f g
  exact ⟨w,r,f,g⟩

lemma valid : Often ((plan r).Valid dial) := by
  have n : glim cap ^ 16 ≤ glim r.N := by
    rw [glim_cap]
    exact (pow_le_pow_right₀ rich.one_lt.le (by decide : 16 ≤ 20)).trans h.many
  have c : 1 < glim cap := by rw [glim_cap]; exact rich.one_lt
  have g : Often (∀ i, rented (shave (r.x i))) :=
    often_forall.mpr fun i => (shave_ok (h.bench i.1) (h.cheap i)).1
  pulse [h.law, n, c, g] with l n c g
  exact valid_of l n c g

lemma close (i : ∀ [Tick], r.cell) : Hazy (r.x i) (shave (r.x i)) :=
  (shave_ok (h.bench i.1) (h.cheap i)).2

end Setup

structure Success (d : ∀ [Tick], (plan r).Draw) : Prop extends Setup r where
  passed : Often (pass r d)

lemma Setup.first (h : Setup r) : Success (start r) := by
  refine ⟨h,?_⟩
  pulse [h.works, h.valid] with w v
  apply Classical.epsilon_spec
  obtain ⟨d, hd⟩ := w.sampling.board _ _ v
  exact ⟨d, _, by linarith [v.pos], by linarith [v.lt], hd⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Firing
