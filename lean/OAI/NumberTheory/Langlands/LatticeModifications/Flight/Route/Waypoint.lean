module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Route
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RasterOps
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Reachability on rasters

Pad a panel left to `-d`. Then `0` reaches all nonnegative
points, using the last two arrows of the Koszul resolution.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight.Route

open CategoryTheory.Langlands

open Pair _root_.CategoryTheory
open scoped Ac

variable {ι : Type} {D : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]
    {s : Sky ι D E} {a : ι → ℚ} {Q : Price D}
    {B : ℕ → D} {T : D} {q : ∀ n, B n ⟶ T}

section

variable {s₀ : Format} {R : Screen s₀ D E} {v : AF D.ac E}

lemma reaches_last
    (proj : R.Projects Q)
    (take : ∀ i, Taken s a (R.view i))
    (gen : s.Generates a q)
    (t : s₀.Test) (k : ℕ) (hk : s₀.last t = k+1)
    (r : Draft.Reaches q v (R.view (s₀.atTerm t k))) :
    Draft.Reaches q v (R.view (s₀.atTerm t (k+1))) := by
  let f (j) := R.view (s₀.atTerm t j)
  have chain {X} (h : s.Lit a X) :
      ExactChain (fun j => (R.edge t j).app (D.pack X)) :=
    proj.good.tests (taken_pos take h) t
  have epi {X} (h : s.Lit a X) : ((R.edge t k).app (D.pack X)).Epic :=
    ((chain h).exact k).epic_iff.mpr ((proj.late _ t _ (by omega)).eq_to _)
  cases k with
  | zero =>
    refine .lace (0 : AT (f 0) (f 0)) (R.edge t 0)
      ((take _).generates gen) r ?_ (epi gen.target) (by simp) (fun n => epi (gen.source n))
    simp [ExactA, (chain gen.target).monic.eq_zero, eq_comm]
  | succ j =>
    exact .lace (R.edge t j) (R.edge t (j+1)) ((take _).generates gen) r
      ((chain gen.target).exact j) (epi gen.target)
      (fun n => ((chain (gen.source n)).exact j).seq_eq_zero) (fun n => epi (gen.source n))

end

open Panel
variable {d : ι → ℕ} {p : Panel d}

/-- From zero to any nonnegative point by positive steps. -/
lemma progress (pad : ∀ i, p.lo i ≤ -(d i : ℤ)) (y : p.Point) (hy : 0 ≤ y.val) :
    y.val = 0 ∨ ∃ t : p.Test,
      t.point (fun _ => true) = y ∧ ∀ i : t.Layer (d t.i), 0 ≤ (t.pt i).val ∧ t.pt i < y := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  have : ¬ y.val ≤ 0 := fun le => hn (le.antisymm hy)
  obtain ⟨i,hi⟩ := not_forall.mp this
  change ¬ y.val i ≤ 0 at hi
  let x : p.Point := ⟨y.val - Probe.axis i ((d i : ℤ)+1), by
    intro j
    have := y.property j
    rcases eq_or_ne j i with rfl | h
    · rw [Pi.sub_apply, Probe.axis_here]; have := pad j; omega
    · simpa [h]⟩
  let t : p.Test := ⟨x, i, by simp [x]; have := y.property i; omega⟩
  refine ⟨t, Subtype.ext (by simp [Test.point_val, Test.wt_top, Test.size, x, t]), fun s => ?_⟩
  have eq : (t.pt s).val = y.val - Probe.axis i 1 := by
    rw [Test.pt, Test.point_val, show t.wt s.val = _ from s.property]
    ext j
    rcases eq_or_ne j i with rfl | h
    · simp [x, t]; omega
    · simp [x, t, h]
  change _ ∧ (t.pt s).val < y.val
  rw [eq]
  refine ⟨fun j => ?_, (show _ ≤ y.val from fun j => ?_), fun h => ?_⟩
  · rcases eq_or_ne j i with rfl | h
    · simp; omega
    · simpa [h] using hy j
  · rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h]
  · simpa using h i

lemma unique (t : p.Test) : Subsingleton (t.Layer t.size) := by
  have h (s : t.Layer t.size) (i) : s.val i = true := by
    by_contra hn
    have : t.wt s.val < t.size := calc
      _ < ∑ _ : Fin t.size, (1:ℕ) := Finset.sum_lt_sum
        (fun j _ => by split <;> omega) ⟨i, Finset.mem_univ _, by simp [hn]⟩
      _ = _ := by simp
    exact this.ne s.property
  exact ⟨fun s s' => Subtype.ext (funext fun i => (h s i).trans (h s' i).symm)⟩

variable [Finite ι]

lemma padded {r : Raster p D E} {b}
    (le : a ≤ 0)
    (pad : ∀ i, p.lo i ≤ -(d i : ℤ))
    (proj : (r.screen b).Projects Q)
    (corner : ∀ x : p.Point, x.val = 0 → Nonempty (AI (s.test 0) (r.view x)))
    (take : ∀ x, Taken s a (r.view x))
    (gen : s.Generates a q)
    (y : p.Point) (hy : 0 ≤ y.val) :
    Draft.Reaches q (s.test 0) (r.view y) := by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    rcases progress pad y hy with z|⟨t,rfl,h⟩
    · exact .iso (.corner (gen.generates le)) (corner y z).some
    have pred : Draft.Reaches q (s.test 0) ((r.screen b).view (atTerm t (d t.i))) :=
      .sum fun i => ih _ (h i).2 (h i).1
    have := unique t
    let last : t.Layer t.size := ⟨_, t.wt_top⟩
    exact .iso (reaches_last proj (fun _ => .sum fun _ => take _) gen t (d t.i) rfl pred)
      (sumAF.singleton (fun i => r.view (t.pt i)) last)

public theorem unpadded {r : Raster p D E} {b}
    (le : a ≤ 0)
    (pad : ∀ i, p.lo i ≤ -(d i : ℤ))
    (proj : (r.screen b).Projects Q)
    (corner : ∀ x : p.Point, x.val = 0 → Nonempty (AI (s.test 0) (r.view x)))
    (take : ∀ x, Taken s a (r.view x))
    {p₀ : Panel d} {r₀ : Raster p₀ D E}
    (small : ∀ x, Taken s 0 (r₀.view x))
    (sub : ∀ x, ∃ y : p.Point, 0 ≤ y.val ∧ Nonempty (AI (r.view y) (r₀.view x)))
    (b₀ : Budget) :
    Landmark s (r₀.screen b₀) a :=
  ⟨le, fun _ => .sum fun _ => small _, fun gen _ => .sum fun i =>
    let ⟨y,h,⟨e⟩⟩ := sub (entry b₀ _ i)
    .iso (padded le pad proj corner take gen y h) e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Flight.Route
