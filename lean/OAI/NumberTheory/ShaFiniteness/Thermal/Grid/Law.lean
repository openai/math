module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Grid.Slot

/-!
## Joint score law of a probe leg and the probe root
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal.Input
open MeasureTheory
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}

variable (D)

abbrev Ω := D.Slot × D.Slot

def R (x : D.Ω) := D.score x.1
def X (x : D.Ω) := D.score x.2

lemma R_bound (x) : D.R x ∈ Set.Icc (-M p) (M p) := D.bound _
lemma X_bound (x) : D.X x ∈ Set.Icc (-M p) (M p) := D.bound _

variable (l : Option ι)

/-- Witnessing flat for one leg. -/
structure Witness where
  S : Set (F L)
  hs : MaxFlat S
  root : D.probe none ∈ S
  leg : D.probe l ∈ S
  μ : Measure (F L → ℝ)
  m : ScoreLaw S μ

def wit : D.Witness l := Classical.choice (by
  obtain ⟨S,hs,r,x⟩ := exists_maxFlat_pair (D.probe none) (D.probe l)
  obtain ⟨μ,m⟩ := hs.scores
  exact ⟨⟨S,hs,r,x,μ,m⟩⟩)

def readSlot (ω : F L → ℝ) : D.Ω := (D.slot (ω (D.probe none)), D.slot (ω (D.probe l)))

def law := Read.ofMap (D.wit l).μ (D.readSlot l)

lemma law_run (f) : D.law l f = ∫ ω, f (D.readSlot l ω) ∂(D.wit l).μ := by
  have := (D.wit l).m.finite
  refine Read.ofMap_run _ ?_ _
  exact (D.slot_measurable.comp (measurable_pi_apply _)).prodMk
    (D.slot_measurable.comp (measurable_pi_apply _))

lemma law_const (c) : D.law l (fun _ => c) = c := by
  rw [law_run, integral_const, (D.wit l).m.mass, rate_F, D.S.total_eq, one_mul, one_smul]

lemma law_diag {f g} (h : ∀ j, f (j,j) = g (j,j)) : D.law none f = D.law none g := by
  rw [law_run, law_run]
  exact integral_congr_ae (.of_forall fun _ => h _)

/-- Representation of a flag on the joint law. -/
structure Reads (T : F L) (f : D.Ω → ℝ) : Prop where
  mem : T ∈ (D.wit l).S
  ae : ∀ᵐ ω ∂(D.wit l).μ, ω T = f (D.readSlot l ω)

lemma reads_R : D.Reads l (D.probe none) D.R :=
  ⟨(D.wit l).root, D.ae_score (D.wit l).m (D.wit l).root⟩

lemma reads_X : D.Reads l (D.probe l) D.X :=
  ⟨(D.wit l).leg, D.ae_score (D.wit l).m (D.wit l).leg⟩

lemma reads_anchor (z) : D.Reads l (anchor z) (fun _ => z) :=
  ⟨(D.wit l).hs.anchor_mem _, (D.wit l).m.ae_anchor z⟩

lemma reads_top : D.Reads l (indic (⊤ : L)) (fun _ => 1) := by
  rw [show indic (⊤ : L) = anchor 1 from ind_top]
  exact D.reads_anchor ..

namespace Reads
variable {D l} {T Y : F L} {f g : D.Ω → ℝ} (h : D.Reads l T f)

include h

lemma shift (z) : D.Reads l (shift T z) (fun x => f x + z) := by
  refine ⟨(D.wit l).hs.shift_mem h.mem _, ?_⟩
  filter_upwards [h.ae, (D.wit l).m.ae_shift h.mem z] with ω h₁ h₂
  rw [h₂,h₁]

lemma sup (h' : D.Reads l Y g) : D.Reads l (T ⊔ Y) (fun x => max (f x) (g x)) := by
  refine ⟨(D.wit l).hs.sup_mem h.mem h'.mem, ?_⟩
  filter_upwards [h.ae, h'.ae, (D.wit l).m.ae_sup h.mem h'.mem] with ω hx hy e
  rw [e,hx,hy]

lemma ind_cut (z) :
    D.Reads l (indic (cut T z)) (fun x => if z ≤ f x then 1 else 0) := by
  refine ⟨(D.wit l).hs.cut_mem h.mem z, ?_⟩
  filter_upwards [h.ae, (D.wit l).m.ae_ind_cut (D.wit l).hs h.mem z] with ω hx e
  rw [hx] at e
  exact e

lemma law : D.law l f = len T := by
  have e := (D.wit l).m.integral h.mem
  rw [one_mul] at e
  rw [← e, law_run]
  exact (integral_congr_ae h.ae).symm

lemma pair (h' : D.Reads l Y g) : D.law l (fun x => f x * g x) = pair T Y := by
  have e := (D.wit l).m.integral_mul h.mem h'.mem
  rw [one_mul] at e
  rw [← e, law_run]
  exact (integral_congr_ae (h.ae.and h'.ae |>.mono fun _ he => congrArg₂ _ he.1 he.2)).symm

/-- Scalar expression for fresh thermal mass. -/
lemma mass {U} (hu : D.Reads l (indic U) g) {a s : ℝ} (ha : a ≠ 0) (hs : 0 ≤ s) (c : Capped T) :
    mass a (dil s T) U = D.law l (fun x => g x * exp (a * (s * f x))) := by
  rw [law_run, mass_eq (D.wit l).hs (D.wit l).m ((D.wit l).hs.flat.dil_mem h.mem s)
    (c.dil s) hu.mem ha]
  apply integral_congr_ae
  filter_upwards [h.ae, hu.ae, (D.wit l).m.ae_dil h.mem hs] with ω hx hu e
  rw [e,hx,hu]

end Reads

lemma X_mean : D.law l D.X = 0 := (D.reads_X l).law.trans (D.centered _)
lemma R_mean : D.law l D.R = 0 := (D.reads_R l).law.trans (D.centered _)

lemma variance (i : ι) : 1 - δ p ≤ D.law (some i) (fun x => (D.X x - D.R x)^2) := by
  have r := D.reads_R (some i)
  have x := D.reads_X (some i)
  refine (D.radius i).trans_eq ?_
  rw [dist_sq_eq, ← pair_self, ← pair_self, ← r.pair r, ← x.pair x, ← r.pair x,
    ← Read.add, ← Read.mul, ← Read.sub]
  exact Read.congr _ (fun _ => by ring)

/-- Indicator of the first j root slots (j ranges over the boundaries). -/
def stripe (j : D.Edge) (x : D.Ω) : ℝ := if x.1.castSucc < j then 1 else 0

lemma stripe_succ (j : D.Slot) (x) :
    D.stripe j.succ x = if x.1 ≤ j then 1 else 0 := by
  simp [stripe, Fin.castSucc_lt_succ_iff]

lemma stripe_diff (j : D.Slot) (x) :
    D.stripe j.succ x - D.stripe j.castSucc x = if x.1 = j then 1 else 0 := by
  rw [stripe_succ, stripe]
  rcases lt_trichotomy x.1 j with h|h|h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [h.not_ge, h.not_gt, h.ne']

lemma reads_wall (j) : D.Reads l (indic (D.wall j)) (D.stripe j) := by
  induction j using Fin.cases with
  | zero =>
    rw [wall_zero, show indic (⊥ : L) = 0 from ind_bot,
      show D.stripe 0 = fun _ => 0 from funext fun x => by simp [stripe]]
    exact ⟨(D.wit l).hs.flat.zero_mem, (D.wit l).m.ae_zero⟩
  | succ j =>
    rw [wall_succ, show D.stripe j.succ = (fun x => if D.score j ≤ D.R x then 1 else 0) from
      funext fun x => by simp only [stripe_succ, R, D.score_anti.le_iff_ge]]
    exact (D.reads_R l).ind_cut _

end OAI.NumberTheory.ShaFiniteness.Thermal.Input
