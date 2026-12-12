module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Fast
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Packets
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ProductBudget

/-!
# Compiling a parcel

A receipt gives a parcel on its arithmetic outfit.
In `sem_outfit` we give the play comparison in more
generality (no determinant requirements).

Here we parameterize the parcel construction on the
input lemma guaranteeing pilot earnings from gate ratings
(`Paid`).

Credits as in `Maker`, `Spot`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice PeriodBounds Puiseux Filter
attribute [local instance] clipTail

variable {ι J K : Type} [Fintype J] [Field K] {X Z : Reg ι}

/-- Gate-free scripts have arithmetic meaning permutation too. -/
lemma Script.denote_wheel {G : Reg ι → Type*} {R : Type*} [CommRing R]
    (i : ι) (f : ∀ Y, G Y → Matrix.GeneralLinearGroup (Y i) R)
    {s : Script G X} (h : s.gates = []) :
    s.denote i f = glPerm R (s.wheel i) := by
  induction s with
  | leaf => cases h
  | perm => rfl
  | seq a b u v =>
    rw [gates, List.append_eq_nil_iff] at h
    rw [denote, u h.1, v h.2, ← map_mul]
    rfl
  | tensor a b u v =>
    rw [gates, List.append_eq_nil_iff] at h
    rw [denote, u h.1, v h.2]
    exact Units.ext (Equiv.pmat_prodCongr ..).symm
  | reindex e a u =>
    rw [denote, u h]
    apply Units.ext
    change Matrix.reindex (e i) (e i) ((a.wheel i).pmat R) =
      (((e i).symm.trans (a.wheel i)).trans (e i)).pmat R
    rw [Equiv.reindex_pmat, Equiv.pmat_trans, Equiv.pmat_trans, Matrix.mul_assoc]

section
variable [OperatorBounds] (C : PriceSystem ι) [CompleteSpace C.fire.Top]
    (p : ι → Port J K C.fire) {c : ℝ}

lemma Script.act_fleet {r : Script (Fleet J K) X}
    (h : r.All fun _ g => ∀ᶠ i in C.U, (p i).Rated (C.t i) c (g i))
    (y : Hall C (X.safe C.mood)) :
    (pilot C.mood p _ r.fleet).act C y = r.play C (pilot C.mood p) y :=
  Mov.act_congr (r.eventually_fleet_pilot h) y

lemma ScoredGateTerm.sem_outfit (b : Cable X) (q : Plan (Fleet J K) X)
    (h : q.All fun a _ => a.1.All fun _ g => ∀ᶠ i in C.U, (p i).Rated (C.t i) c (g i)) :
    sem C p b q.outfit = planEval C (pilot C.mood p) b q := by
  rw [sem, Plan.outfit, Sheet.play_relabel]
  exact Sheet.play_congr _ _ _ (h.imp fun _ _ ha => Script.act_fleet C p ha _)

end

namespace Plan
omit [Fintype J]

variable (q : Plan (Fleet J K) X)

lemma size_outfit : q.outfit.size = q.size := Sheet.size_relabel ..

lemma marks_outfit {B : ℝ} (h : Sheet.Marks B q) : q.outfit.Marks B :=
  h.relabel _

lemma guard_outfit {w : ℝ} (h : q.Guard w) :
    q.outfit.Sealed ((fun _ => 1),0) w := by
  have e : (Script.ident (G := Fleet J K) X).fleet = fun _ => 1 :=
    funext fun _ => Script.fleet_ident _
  rw [← e]
  exact Sheet.sealed_relabel h _

lemma all_outfit (P : Fleet J K X × (ι → ℝ) → ℝ → Prop) :
    q.outfit.All P ↔ q.All fun a => P (a.1.fleet, a.2) := Sheet.all_relabel ..

end Plan

namespace EvaluationScale

/-- Gate earnings from port ratings on the east. -/
def Paid : Prop :=
  ∀ {ι J K : Type} [Fintype J] [Field K] [OperatorBounds]
    (C : PriceSystem ι) [CompleteSpace C.fire.Top]
    (_ : ∀ i, C.side i = .east) (p : ι → Port J K C.fire)
    {c : ℝ} {X : Reg ι} {g : Fleet J K X},
    (∀ᶠ i in C.U, (p i).Rated (C.t i) c (g i)) →
    Earnings C (pilot C.mood p) c X g

variable {d : EvaluationScale ι} {n M w : ℕ} {ε : ℝ} {x : Seed (Fleet J K) X}

namespace AdmissibleEvaluation

variable [OperatorBounds] {C : PriceSystem ι} {p : ι → Port J K C.fire}

lemma rated (t : d.AdmissibleEvaluation n x C p) :
    x.All fun _ g => ∀ᶠ i in C.U, (p i).Rated (C.t i) (n * d.R) (g i) :=
  Seed.eventually_all.mp (t.spot.mono fun _ h => h.imp fun _ _ h => h.rated)

lemma earns [CompleteSpace C.fire.Top] (pay : Paid) (t : d.AdmissibleEvaluation n x C p) :
    x.All (Earnings C (pilot C.mood p) (n * d.R)) :=
  t.rated.imp fun _ _ h => pay C t.east p h

end AdmissibleEvaluation

def stamp (n M : ℕ) := tariff M M + (tariff n M + tariff M M)

namespace Receipt

variable {b : Cable (X.prod Z)} {q : Plan (Fleet J K) (X.prod Z)}
variable (h : d.Receipt n M w ε x b q)
include h

lemma carries_outfit [NumberField K] (i) {e : J → ℕ+} (T : GrowthBudget K e)
    (hx : x.All fun _ g => T.Carries (g i)) :
    q.outfit.All fun a _ => (T.dilate (2^M)).Carries (a.1 i) :=
  (q.all_outfit _).mpr
    ((Pairing.Term.all_and.mpr ⟨h.reads.given hx, h.form.depth⟩).imp fun _ _ a =>
      Script.carries_fleet_depth a.1 a.2)

lemma spot_outfit (i) {f : ValuationType} [CompleteSpace f.Top] (p : Port J K f) (t c : ℝ)
    (ht : 0 < t) (hc : 0 ≤ c) (hx : x.All fun _ g => p.Spot t c (g i)) :
    q.outfit.All fun a _ => p.Spot t (2^M * c) (a.1 i) := by
  apply (q.all_outfit _).mpr
  refine (Pairing.Term.all_and.mpr ⟨h.reads.given hx, h.form.depth⟩).imp fun a _ h =>
    (Script.spot_fleet h.1).mono ht (mul_le_mul_of_nonneg_right ?_ hc)
  exact_mod_cast a.1.length_gates_le.trans (Nat.pow_le_pow_right (by decide) h.2)

section

variable [OperatorBounds] {C : PriceSystem ι} [CompleteSpace C.fire.Top] {p : ι → Port J K C.fire}

lemma sem (t : d.AdmissibleEvaluation n x C p) :
    ScoredGateTerm.sem C p b q.outfit = planEval C (pilot C.mood p) b q :=
  ScoredGateTerm.sem_outfit _ _ _ _ (h.reads.given t.rated)

lemma endpoints (pay : Paid) (t : d.AdmissibleEvaluation n x C p) :
    q.outfit.All fun a _ => d.Fast (stamp n M) (b.eval C) (ScoredGateTerm.start C p b a.1) := by
  apply (q.all_outfit _).mpr
  refine (Pairing.Term.all_and.mpr ⟨Pairing.Term.all_and.mpr ⟨h.reads.given t.rated,
    h.reads.given (t.earns pay)⟩, h.form.depth⟩).imp fun a _ ha => ?_
  simp only [ScoredGateTerm.start]
  rw [Script.act_fleet C p ha.1.1]
  have f := h.stage.fast t.trial
  exact f.symm.trans (f.play ha.2 ha.1.2)

lemma eventually_spot (t : d.AdmissibleEvaluation n x C p) :
    q.outfit.All fun a _ =>
      ∀ᶠ i in C.U, (p i).Spot (C.t i) (2^M * (n * d.R)) (a.1 i) :=
  Pairing.Term.eventually_all.mp (t.spot.mono fun i hi =>
    h.spot_outfit _ _ _ _ (C.t_pos i) (mul_nonneg (Nat.cast_nonneg _) d.hR.le) hi)

end

theorem parcel (pay : Paid) : d.ApproximationWitness n M w (stamp n M) ε x b q.outfit where
  aux := h.aux
  stage := h.stage
  size := q.size_outfit.trans h.size
  marks := q.marks_outfit h.form.marks
  guard := q.guard_outfit h.guard
  reads := (q.all_outfit _).mpr ((Pairing.Term.all_and.mpr ⟨h.reads,h.form.depth⟩).imp
    fun a _ ha => ⟨a.1,rfl,ha.1,ha.2,fun C _ p t y => Script.act_fleet C p
      (Script.all_iff.mpr fun _ h => Seed.all_iff.mp t.rated _ (ha.1 h)) y⟩)
  wire_gates hx := by
    apply (q.all_outfit _).mpr
    refine Pairing.Term.All.imp h.reads (fun a _ ha i => ⟨a.1.wheel i, ?_⟩)
    rw [hx] at ha
    exact Script.denote_wheel i (fun _ g => g i) (List.subset_nil.mp ha)
  carries i _ T := h.carries_outfit i T
  spot i _ _ p := h.spot_outfit i p
  pulse C t := h.stage.lat_pulse t
  rapid C t := ((h.stage.fast t).mono (Nat.le_add_right ..)).rapid
  traces C _ p t := (h.eventually_spot t).imp fun _ _ ha =>
    ⟨ha, fun _ => pilot_spec (ha.mono fun _ g => g.rated)⟩
  endpoints C _ p t := h.endpoints pay t
  strip C _ p t := by rw [h.sem t]; exact h.guard.strip _ _
  cost C _ p t := by rw [h.sem t]; exact h.cost _ t.trial _ (t.earns pay)
  compare C _ p r c t u g := by
    rw [h.sem t, h.sem u]
    rw [← h.size]
    exact Sheet.dist_play _ _ q _ ((Pairing.Term.all_and.mpr ⟨h.reads,h.form.depth⟩).imp
      fun a _ ha => g a.1 ha.1 ha.2)

end Receipt
end EvaluationScale

/-- ApproximationWitness service from the common-input compiler. -/
theorem pairApproximation [CommonInput] (pay : EvaluationScale.Paid) : PairApproximation where
  ready n ε he := by
    obtain ⟨m⟩ := Maker.available n he
    refine ⟨⟨m.M, m.w, EvaluationScale.stamp n m.M, m.w_pos, m.w_le, ?_⟩⟩
    intro ι J K _ _ X d x hx
    obtain ⟨Z,b,h⟩ := m.make d x hx
    refine ⟨Z,b,fun u => ?_⟩
    obtain ⟨q,hq⟩ := h u
    exact ⟨q.outfit, hq.parcel pay⟩

end OAI.NumberTheory.Transcendence.VolumeComparison
