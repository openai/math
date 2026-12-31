module

public import OAI.NumberTheory.Langlands.LatticeModifications.CastProof.Splitting.Curtain
public import OAI.NumberTheory.Langlands.AG.QC.HomObj
public import OAI.NumberTheory.Langlands.AG.QC.Total
import OAI.NumberTheory.Langlands.HasRankLinearMap
import OAI.NumberTheory.Langlands.Diagonals
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A pivot stratum is a vector bundle on reduced points
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.CastProof.Splitting
open _root_.CategoryTheory AG Space Function

variable {k : Type} [CommRing k] {X : Space k} {M : QC X} {ι : Type}
  [Fintype ι] {r : ℕ} {A B : CommAlgCat.{0} k}
  (d : Splitting ι M) {β : Type} [LinearOrder β] (s : ι ↪ β) (t : Finset ι)

abbrev Swap := {a : t × ι // a.2 ∉ t ∧ s a.1 < s a.2}

def velvet : QC X :=
  QC.qsum fun a : Swap s t => QC.homObj ⟨_, (d.line a.val.2).isBundle⟩ (d.D a.val.1)

lemma velvet_rank : (d.velvet s t).HasRank (Nat.card (Swap s t)) :=
  fun _ x => HasRank.piLine (fun a => (d.line a.val.2 x).linearMap (d.line a.val.1 x))

variable {d s t}
open Classical in
def stitch {a : X A} (v : (d.velvet s t).obj a) (i : t) (j : ι) :
    (d.D j).obj a →ₗ[A] (d.D i).obj a :=
  if h : j ∉ t ∧ s i < s j then v ⟨(i, j), h⟩ else 0

lemma stitch_map {a : X A} (v : (d.velvet s t).obj a) (φ : A ⟶ B) (i : t) (j : ι) (y) :
    stitch ((d.velvet s t).map φ rfl v) i j ((d.D j).map φ rfl y) =
      (d.D i).map φ rfl (stitch v i j y) := by
  unfold stitch
  split
  · exact QC.happ_map φ rfl (v ⟨(i, j), ‹_›⟩) y
  · simp

variable (d s)
def run (e : t.card = r) (v : (d.velvet s t).total A) : Grass M r A :=
  ⟨v.1, (d.prescribe e v.1 (stitch v.2)).choose⟩

lemma run_pivot (e : t.card = r) (v : (d.velvet s t).total A) :
    d.Pivot t (d.run s e v) :=
  (d.prescribe e v.1 (stitch v.2)).choose_spec.choose

lemma run_entry (e : t.card = r) (v : (d.velvet s t).total A) (i : t) (j) (n : j ∉ t) :
    (run_pivot d s e v).entry i j = stitch v.2 i j :=
  (d.prescribe e v.1 (stitch v.2)).choose_spec.choose_spec i j n

def chart (e : t.card = r) : (d.velvet s t).total ⟶ Grass M r where
  app := d.run s e
  naturality φ v := by
    refine congrArg (Grass.Point.mk _) (Pivot.ext (d.run_pivot s e _)
      ((d.run_pivot s e v).map φ) (fun i j n => ?_))
    apply ((d.D j).isBC (x := v.1) φ rfl).ext
    intro y
    erw [run_entry d s e ((d.velvet s t).total.map φ v) i j n,
      (d.run_pivot s e v).entry_map i j φ y, run_entry d s e v i j n]
    exact stitch_map v.2 φ i j y

variable {d} {x : Grass M r A}

def Pivot.cash (s : ι ↪ β) (h : d.Pivot t x) : (d.velvet s t).total A :=
  ⟨x.base, fun a => h.entry a.val.1 a.val.2⟩

lemma cash_run (e : t.card = r) (v : (d.velvet s t).total A) :
    (run_pivot d s e v).cash s = v :=
  QC.total_ext rfl (funext fun a =>
    (run_entry _ _ _ _ _ _ a.property.1).trans (dite_eq_left a.property))

instance chart_mono (e : t.card = r) : Mono (d.chart s e) := by
  refine (Space.mono_iff_injective _).mpr (fun A u v w => ?_)
  have g {x y : Grass M r A} (hx : d.Pivot t x) (hy : d.Pivot t y) (l : x = y) :
      hx.cash s = hy.cash s := by cases l; rfl
  rw [← cash_run s e u, ← cash_run s e v]
  exact g _ _ w

lemma fiber_zero [IsReduced A] {a : X A} (z : M.obj a) (h : M.IsBundle)
    (hz : ∀ p, M.map (toResidue p) rfl z = 0) : z = 0 := by
  have := (h a).projective
  apply (Module.forall_dual_apply_eq_zero_iff A z).mp
  intro f
  have : f z ∈ nilradical A := by
    rw [nilradical_eq_sInf, Ideal.mem_sInf]
    intro I prime
    change I.IsPrime at prime
    apply Ideal.algebraMap_residueField_eq_zero.mp
    let p : PrimeSpectrum A := ⟨I, prime⟩
    obtain ⟨g, eg, -⟩ := M.isBC (x := a) (toResidue p) rfl
      (((QC.unit X).mapL (x := a) (toResidue p) rfl).comp f)
    exact (eg z).symm.trans ((congrArg g (hz p)).trans (map_zero _))
  simpa using this

lemma range_chart [IsReduced A] (e : t.card = r) :
    x ∈ Set.range (d.chart s e).app ↔ ∀ p, point x p ∈ d.patch s r t := by
  constructor
  · rintro ⟨v, rfl⟩ p
    rw [← point_toResidue, ← (d.chart s e).naturality]
    refine ((d.run_pivot s e _).patch_field).mpr (fun i j n lt y => ?_)
    rw [run_entry _ _ _ _ _ _ n, stitch, dite_eq_right (fun h => lt.not_gt h.2)]
    rfl
  intro hr
  have h := (pivot_curtain e).mpr (fun p => (hr p).1)
  refine ⟨h.cash s, congrArg (Grass.Point.mk _) (Pivot.ext (d.run_pivot s e (h.cash s)) h
    (fun i j n => ?_))⟩
  refine (run_entry _ _ e _ i j n).trans ?_
  unfold stitch
  split
  · rfl
  next k =>
    have l := lt_of_le_of_ne (not_lt.mp (fun e => k ⟨n, e⟩))
      (s.injective.ne (fun e => n (show j ∈ t from (e : j = i.val) ▸ i.property)))
    symm; apply LinearMap.ext
    intro y
    apply fiber_zero (h.entry i j y) (d.line i).isBundle
    intro p
    erw [← h.entry_map]
    exact (h.map (toResidue p)).patch_field.mp (by rw [point_toResidue]; exact hr p) i j n l _

end OAI.NumberTheory.Langlands.LatticeModifications.CastProof.Splitting
