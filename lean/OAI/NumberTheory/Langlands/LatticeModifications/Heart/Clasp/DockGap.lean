module

public import OAI.NumberTheory.Langlands.LatticeModifications.DockTint
public import OAI.NumberTheory.Langlands.StepSum

/-!
# Dock: tints and cube gaps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Heart.Clasp

open scoped Ac
open Filter
open Supply
open scoped Topology

open Cube

variable [Serre.Available.{0}] {I : Type} {U : UFrame I} {H : I → Heart}
  {C : Ac.{0}} [Abel C] {E : AF C (step U H).C}

omit [Serre.Available] in
private lemma prodPi {J : Type*} [Fintype J] {X : J → C} (P : ∀ j, Sb (X j)) :
    Sb.prodPi P = Finset.univ.sup (fun j => (bipro.incl X j).push (P j)) := by
  apply eq_of_forall_ge_iff
  intro V
  simp [Sb.prodPi_le_iff, Finset.sup_le_iff, Mor.push_le_iff]

lemma tints_prodPi {J : Type*} [Finite J] {X : J → C} {Y : ∀ i, J → (H i).C}
    {x : ∀ j, Clasp E (X j) (fun i => Y i j)} {P : ∀ j, Sb (X j)} {Q : ∀ i j, Sb (Y i j)}
    (h : ∀ j, (x j).Tints (P j) (fun i => Q i j)) (he : E.Exact) :
    (sum (biproData X) (fun i => biproData (Y i)) x).Tints (Sb.prodPi P)
      (fun i => Sb.prodPi (Q i)) := by
  cases nonempty_fintype J
  simp only [prodPi]
  refine Tints.finSup (fun j => ?_) he _
  exact (h j).push (rel_incl ..) he

variable {n : ℕ} {X : Vtx n → C} {Y : ∀ i, Vtx n → (H i).C}
  {f : ∀ s t, Edge s t → Mor (X s) (X t)}
  {g : ∀ i s t, Edge s t → Mor (Y i s) (Y i t)}
  (x : ∀ s, Clasp E (X s) (fun i => Y i s))

def layer (k : ℕ) :
    Clasp E (bipro fun s : Layer n k => X s) (fun i => bipro fun s : Layer n k => Y i s) :=
  sum (biproData fun s : Layer n k => X s) (fun i => biproData fun s : Layer n k => Y i s)
    (fun s => x s)

variable {x}

omit [Abel C] in
lemma relDiff (h : ∀ s t e, (x s).Rel (x t) (f s t e) (fun i => g i s t e)) (k : ℕ) :
    (layer x k).Rel (layer x (k+1)) (diff X f k) (fun i => diff (Y i) (g i) k) := by
  apply sum_rel
  intro s t
  change (x s).Rel (x t) (bipro.entry (diff X f k) t s)
    (fun i => bipro.entry (diff (Y i) (g i) k) t s)
  simp only [entry_diff]
  by_cases e : Edge s.val t.val
  · simp only [inc_edge e]
    have v : sign s.val t.val ^ 2 = 1 := by rw [pow_two, e.sign_sq]
    rcases sq_eq_one_iff.mp v with v|v
    · simp only [v, one_smul]
      exact h _ _ e
    · simp only [v, neg_smul, one_smul]
      exact (h _ _ e).neg
  · simp only [inc_zero e]
    exact rel_zero ..

variable {P Q : ∀ s, Sb (X s)} {P' Q' : ∀ i s, Sb (Y i s)}

lemma tintLayer (hp : ∀ s, (x s).Tints (P s) (fun i => P' i s)) (he : E.Exact) (k : ℕ) :
    (layer x k).Tints (layerCut X P k) (fun i => layerCut (Y i) (P' i) k) :=
  tints_prodPi (fun s => hp s) he

lemma gapLimit [Measured C] {r : ℝ}
    (h : ∀ s t e, (x s).Rel (x t) (f s t e) (fun i => g i s t e))
    (hp : ∀ s, (x s).Tints (P s) (fun i => P' i s))
    (hq : ∀ s, (x s).Tints (Q s) (fun i => Q' i s)) (he : E.Scales r) (k : ℕ) :
    Tendsto (fun i => len _ (gap (Y i) (g i) (P' i) (Q' i) k)) U.f
      (𝓝 (r * len _ (gap X f P Q k))) := by
  have a := he.exact
  refine Tints.defectLimit (x := layer x k) ?_ ?_ he
  · exact (tintLayer hp a k).infOp ((tintLayer hq a _).pullOp (relDiff h k) a) a
  · cases k with
    | zero => exact tintLayer hq a 0
    | succ k => exact (tintLayer hq a _).sup ((tintLayer hp a k).push (relDiff h k) a) a
