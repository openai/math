module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Forecast
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch
public import OAI.NumberTheory.Langlands.LatticeModifications.Matched
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Wavy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.CrossNear
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid

/-!
# Calibrating the arc tests for sampling

For a view with prescribed curvature and correction
coming from a legal venue (including exchanges), choose canopies
realizing that prescription: the canopy voltage cost is the correction,
and every meromorphic arc gets an accent with the prescribed charge.

Works also for nearby tags; "nearby" and the pole controls are uniform.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Wall
variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {v : Venue l y} {Z : Finset ℕ}
  {I : Type} [Fintype I] [DecidableEq I] {w : Viewlet l y I}
  {Q : Shape (l.roster I)} {C C' : Scene Q l.field}

structure Tuned (h : w.Sees v C') (hv : w.Views Z) (V : C.Strings → ℝ)
    (weight : Q.Panel → ℝ) (votes : Arrays S Z) (b P : ℝ) (B : ℕ) (D : ℝ) where
  camp : Camp v Z
  lift : v.Pose Z → camp.D
  through (a) : camp.pose (lift a) = a
  budget : B * b ≤ P
  good : camp.Good P B
  shift {z a} : Scene.CrossNear (fun _ _ => D) z (h.strings hv.mem a) →
    cost votes (camp.volt (lift a)) = V z
  arc (X : Sheet p) {f : X.Pt → v.Pose Z}
    (label : ∀ z z', (f z).label = (f z').label)

    (offset : ∀ z z', (f z).offset = (f z').offset)
    (y : C'.Path X.A) {N r} (hr : r ∈ Set.Icc 0 b) (hy : y.Harbor r N)
    (path : ∀ z, h.strings hv.mem (f z) = y.strings z) :
    ∃ ξ, camp.Accent X P (B*r) N (fun z => lift (f z)) ξ ∧
      ∀ z, cost votes (ξ z) = y.current weight z

lemma Tuned.aw {h : w.Sees v C'} {hv : w.Views Z} {V : C.Strings → ℝ}
    {weight : Q.Panel → ℝ} {votes : Arrays S Z} {b P : ℝ} {B : ℕ} {D : ℝ}
    (t : Tuned h hv V weight votes b P B D)
    {rain allowed H P' ε N} (g : Forecast v Z rain allowed votes H P' ε N)
    (hp : P ≤ P') (hn : B ≤ N)
    (X : Sheet p) {f : X.Pt → v.Pose Z} (ok : ∀ z, f z ∈ allowed)
    (label : ∀ z z', (f z).label = (f z').label)
    (offset : ∀ z z', (f z).offset = (f z').offset)
    (y : C'.Path X.A) {r} (hr : r ∈ Set.Icc 0 b) (hy : y.Harbor r N)
    (path : ∀ z, h.strings hv.mem (f z) = y.strings z) :
    X.AW (ε * (B*r)) (fun z => g.u t.camp (t.lift (f z)) - y.current weight z) := by
  obtain ⟨ξ,a,c⟩ := t.arc X label offset y hr hy path
  simp_rw [← c]
  refine g.arc (t.good.mono hp hn) X ⟨?_, ?_⟩ (a.mono hp le_rfl le_rfl) ?_

  · exact mul_nonneg (Nat.cast_nonneg _) hr.1
  · exact (mul_le_mul_of_nonneg_left hr.2 (Nat.cast_nonneg _)).trans (t.budget.trans hp)
  · simpa only [t.through] using ok

class TuningAPI : Prop where
  tune {p : Nat.Primes} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {l : S.Scope p} {y : ℕ → S.QuakeShape} {v0 : Venue l y} {A : Badges}
    {I : Type} [Fintype I] [DecidableEq I] {w : Viewlet l y I}
    {Q : Shape (l.roster I)} {C : Scene Q l.field} {s x R weight V}
    (h : w.Matched v0 s x R A C weight V) (sees : w.Sees v0 C) (hv : w.Views A.slots)
    (legal : ∀ k ∈ A.slots, (v0.quake k).Legal)
    (votes : Arrays S A.slots) (eq : votes = (fun k : A.slots => s.tolls x R A k))
    (b : ℝ) (hb : 0 ≤ b) :
    ∃ P : ℝ, 0 < P ∧ ∃ B : ℕ, 0 < B ∧ ∃ D : ℝ, 0 < D ∧
      ∀ ⦃v C'⦄ (h' : w.Sees v (Q := Q) C'), (∀ k : A.slots, TagSynch D (v0.tag k) (v.tag k)) →
        Nonempty (Tuned h' hv V weight votes b P B D)

end OAI.NumberTheory.Langlands.LatticeModifications.Gale

