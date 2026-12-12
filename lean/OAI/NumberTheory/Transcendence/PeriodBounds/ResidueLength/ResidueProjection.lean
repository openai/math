module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Particle
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.PairIsometry

/-!
# Skimming a residue

API over Schanuel.Circuit.Particle, picking the purification
limit (infinite rounds of midpoint dilution). Adapts arguments
from there.

If we have a varying state on A times B and want to return a
state on A in a consistent way, relative to padding with
a fixed spectator b on B, the action is nonexpanding and monoidal.
Also intended for use with costs which are convex and invariant
under adding b. See `skim_bound`.

Application: *Arithmetic estimates* H2 recenter on noncapped states, avoiding keeping
the old registers in the output.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.CAT OAI.NumberTheory.Transcendence.Schanuel.Circuit Particle Filter
open scoped Topology

variable {R : Type*} [GateSystem R] [Coherent R] {X : R → Type*}
    [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [∀ A, Space (X A)]
    {A B C : R}

omit [Coherent R] [IsometricGates X] in
private lemma step_series (p : Particle X A) (n : ℕ) :
    p.step.series n = p.series (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg step ih

/-- Synchronized state comparison, after matching padding by a gate. -/
def ResidueMatch (g : A ⇝ B) (d : ℝ) (p : Particle X A) (q : Particle X B) : Prop :=
  ∃ h : p.bath ⇝ q.bath, run h p.bg = q.bg ∧ dist (run (g ⨷ h) p.body) q.body ≤ d

lemma ResidueMatch.step {p : Particle X A} {q : Particle X B} {g : A ⇝ B} {d : ℝ}
    (e : ResidueMatch g d p q) : ResidueMatch g d p.step q.step := by
  obtain ⟨h,r,hb⟩ := e
  dsimp +instances only [ResidueMatch, Particle.step]
  refine ⟨h ⨷ h, by rw [run_par, r], ?_⟩
  let v := run (g ⨷ h) p.body ⊠ q.bg
  have r₁ : run (g ⨷ h ⨷ h) (run assocG (p.body ⊠ p.bg)) = run assocG v := by
    unfold v; rw [← r]
    circuit
  have r₂ : run (g ⨷ h ⨷ h) (run assocG (run wakeG (p.body ⊠ p.bg))) =
      run assocG (run wakeG v) := by
    unfold v wakeG
    rw [← r]
    circuit
  simp only [(isometry_run _).map_chord]
  rw [r₁, r₂]
  refine (dist_chord_le ..).trans ?_
  simp only [dist_run, v, dist_pack_right]
  linear_combination hb

lemma ResidueMatch.series {p : Particle X A} {q : Particle X B} {g : A ⇝ B} {d : ℝ}
    (e : ResidueMatch g d p q) (n : ℕ) : ResidueMatch g d (p.series n) (q.series n) := by
  induction n with
  | zero => exact e
  | succ n ih => exact ih.step

variable [Saturated X] [∀ A, CompleteSpace (X A)]

def skim (p : Particle X A) : X A := (exists_resolves p).choose

lemma skim_tendsto (p : Particle X A) :
    Tendsto (fun n => delta (atom (skim p)) (p.series n)) atTop (𝓝 0) :=
  (exists_resolves p).choose_spec.tendsto

lemma skim_dist_le (p : Particle X A) (x : X A) :
    dist (skim p) x ≤ delta (atom x) p := by
  have h := (skim_tendsto p).add_const (delta (atom x) p)
  rw [zero_add] at h
  rw [← delta_atom_atom]
  refine ge_of_tendsto' h fun n => (delta_triangle _ (p.series n) _).trans ?_
  rw [delta_comm (atom x) p]
  exact add_le_add le_rfl (delta_series_le ..)

lemma skim_pack (x : X A) (b : X B) : skim ⟨B, b, x ⊠ b⟩ = x := by
  exact dist_le_zero.mp ((skim_dist_le _ x).trans_eq (by rw [delta_atom]; exact dist_self _))

@[simp]
lemma skim_step (p : Particle X A) : skim p.step = skim p := by
  apply dist_le_zero.mp
  rw [← delta_atom_atom]
  have h := (skim_tendsto p.step).add ((skim_tendsto p).comp (tendsto_add_atTop_nat 1))
  rw [add_zero] at h
  refine ge_of_tendsto' h fun n => ?_
  simp only [Function.comp_apply, ← step_series]
  rw [delta_comm (atom (skim p))]
  exact delta_triangle ..

lemma ResidueMatch.dist_le {p : Particle X A} {q : Particle X B} {g : A ⇝ B} {d : ℝ}
    (e : ResidueMatch g d p q) : dist (run g (skim p)) (skim q) ≤ d := by
  have ht := ((skim_tendsto p).add_const d).add (skim_tendsto q)
  rw [zero_add, add_zero] at ht
  refine ge_of_tendsto' ht fun n => ?_
  obtain ⟨h,r,hb⟩ := e.series n
  rw [← dist_pack_right _ _ (q.series n).bg, delta_atom, delta_atom]
  refine (dist_triangle4 _ (run (g ⨷ h) (p.series n).body) (q.series n).body _).trans ?_
  refine add_le_add (add_le_add (le_of_eq ?_) hb) (dist_comm ..).le
  rw [← r, ← run_par, dist_run]

lemma skim_gate (p : Particle X A) (g : A ⇝ B) (h : p.bath ⇝ C) :
    skim ⟨C, run h p.bg, run (g ⨷ h) p.body⟩ = run g (skim p) :=
  (dist_le_zero.mp (ResidueMatch.dist_le ⟨h,rfl,(dist_self _).le⟩)).symm

lemma skim_contr (b : X B) (x y : X (A ◇ B)) :
    dist (skim ⟨B,b,x⟩) (skim ⟨B,b,y⟩) ≤ dist x y := by
  rw [← run_id (skim ⟨B,b,x⟩)]
  refine ResidueMatch.dist_le ⟨idG, run_id _, ?_⟩
  dsimp +instances only
  rw [show run (idG ⨷ idG) x = x by circuit]

private lemma skim_step_tens (p : Particle X A) (q : Particle X B) :
    skim (p.step.tens q.step) = skim (p.tens q) := by
  rw [← skim_step (p.tens q), ← run_id (skim (p.tens q).step)]
  symm
  refine dist_le_zero.mp (ResidueMatch.dist_le ⟨weaveG, ?_, ?_⟩)
  · dsimp +instances only [tens, step, weaveG, wakeG]
    circuit
  · rw [← step_tens, dist_self]

lemma skim_tens (p : Particle X A) (q : Particle X B) :
    skim (p.tens q) = skim p ⊠ skim q := by
  have eq (n : ℕ) : skim ((p.series n).tens (q.series n)) = skim (p.tens q) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [series, series, skim_step_tens, ih]
  have ht := (skim_tendsto p).add (skim_tendsto q)
  rw [add_zero] at ht
  apply dist_le_zero.mp
  refine ge_of_tendsto' ht fun n => ?_
  rw [← eq n]
  refine (skim_dist_le ..).trans ?_
  simp only [delta_atom]
  refine le_trans ?_ (dist_pack_le ..)
  apply le_of_eq
  dsimp +instances only [tens, weaveG, wakeG]
  dist_circuit

/-- Isotropic quasiconvex costs on tuples. -/
structure Tide (X : R → Type*) [Wires X] [∀ A, MetricSpace (X A)]
    [∀ A, Space (X A)] (ι : Type*) where
  cost : ∀ {A}, (ι → X A) → ℝ
  pad : ∀ {A B} (x : ι → X A) (b : X B), cost (fun i => x i ⊠ b) = cost x
  gate : ∀ {A B} (x : ι → X A) (g : A ⇝ B), cost (fun i => run g (x i)) = cost x
  convex : ∀ {A} (x y : ι → X A),
    cost (fun i => chord (x i) (y i) halfTime) ≤ max (cost x) (cost y)
  lsc : ∀ {A} (x : ι → X A) {ε : ℝ}, 0 < ε → ∃ δ, 0 < δ ∧
    ∀ {B} (b : X B) (y : ι → X (A ◇ B)), (∀ i, dist (x i ⊠ b) (y i) < δ) → cost x ≤ cost y + ε

variable {ι : Type*}

omit [Coherent R] [IsometricGates X] [Saturated X] [∀ (A : R), CompleteSpace (X A)] in
private theorem Tide.iterate (t : Tide X ι)
    (n : ℕ) (b : X B) (x : ι → X (A ◇ B)) :
    ∃ (C : R) (d : X C) (y : ι → X (A ◇ C)),
      t.cost y ≤ t.cost x ∧ ∀ i, (⟨C,d,y i⟩ : Particle X A) = series ⟨B,b,x i⟩ n := by
  induction n with
  | zero => exact ⟨B,b,x,le_rfl,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨C,d,y,bnd,h⟩ := ih
    let z := fun i => y i ⊠ d
    let z' := fun i => run wakeG (z i)
    let w := fun i => chord (z i) (z' i) halfTime
    refine ⟨_,d ⊠ d,fun i => run assocG (w i), ?_, fun i => by rw [series, ← h]; rfl⟩
    rw [t.gate w]
    refine (t.convex z z').trans (le_trans ?_ bnd)
    rw [t.gate z, max_self, t.pad y]

theorem skim_bound [Finite ι] (t : Tide X ι)
    (b : X B) (x : ι → X (A ◇ B)) :
    t.cost (fun i => skim ⟨B,b,x i⟩) ≤ t.cost x := by
  apply le_of_forall_pos_le_add
  intro ε he
  let p : ι → Particle X A := fun i => ⟨B,b,x i⟩
  obtain ⟨δ,hδ,F⟩ := t.lsc (fun i => skim (p i)) he
  obtain ⟨n,hn⟩ := (eventually_all.mpr (fun i => (skim_tendsto (p i)).eventually
    (gt_mem_nhds hδ))).exists
  obtain ⟨C,d,y,hc,h⟩ := t.iterate n b x
  refine (F d y fun i => ?_).trans (add_le_add hc le_rfl)
  have e := hn i
  change delta _ (series ⟨B, b, x i⟩ n) < δ at e
  rw [← h, delta_atom] at e
  exact e

end OAI.NumberTheory.Transcendence.PeriodBounds
