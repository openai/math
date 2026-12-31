module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hasse
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flows
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Column
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLedger

/-!
# Enlarging the selected union
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open AG Space Wall Ordnance Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S} {X : A.Rig}

def district (X : A.Rig) (C : X.farm.Crop) (I : Set C.ι) :=
  {x | ∃ i ∈ I, (C.row i).center ⤳ ptMap X.farm.spIncl x}

structure Safe (X : A.Rig) (C : X.farm.Crop) (I : Set C.ι) (r : EPicR X.farm.special.gd) :
    Prop where
  contains (d) : (∀ i, 0 < (C.row i).eval d → i ∈ I) → OpenWall X d r
  load (i) : i ∈ I → 0 ≤ C.load r i

structure Zoned (X : A.Rig) (C : X.farm.Crop) : Prop where
  honest : C.Honest
  closed (I) : IsClosed (district X C I)
  stable (I) : X.farm.special.gd.Stable (district X C I)
  zone (d) : X.zone d = district X C {i | 0 < (C.row i).eval d}
  load {d r} : OpenWall X d r → ∀ i, 0 < (C.row i).eval d → 0 ≤ C.load r i
  fuel {I r} : X.Smolders (district X C I) r → Safe X C I r

lemma Safe.closed {C : X.farm.Crop} (z : Zoned X C) (g : A.Armed) (I : Set C.ι)
    {E : Type*} [TopologicalSpace E] {f : E → EPicR X.farm.special.gd} (p : Pattern f) :
    IsClosed {x | Safe X C I (f x)} := by
  rw [←closure_subset_iff_isClosed]
  intro x hx
  constructor
  · intro d cover
    apply (OpenWall.dual g).mpr
    intro l hl
    exact closure_minimal (fun y hy => hl _ (hy.contains d cover))
      (isClosed_le continuous_const (p.map l).continuous) hx
  · intro i hi
    exact closure_minimal (fun y hy => hy.load i hi)
      (isClosed_le continuous_const (z.honest.continuous_load p i)) hx

lemma Column.Story.larger {c : Column X} {T : Type} {Y : T → Type} {Ω : Type}
    [MeasurableSpace Ω] {a : Assay Y Ω} {q e b} (w : c.Story a q e b)
    (sig : 0 ≤ c.σ) (h g) {u} (hu : 0 ≤ u) (I : Finset c.C.ι)
    (safe : Safe X c.C I (c.polar h))
    (cover : ∀ i, u < c.level (h-g) i → i ∈ I) :
    a.Rank q e (b h) (b g) u (∑ i ∈ I, c.mass h i) := by
  have cost : c.bill h g u ≤ ∑ i ∈ I, c.mass h i := by
    rw [bill, ←Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => cover i (Finset.mem_filter.mp hi).2)
      (fun i hi _ => mul_nonneg sig (safe.load i hi))
  obtain ⟨⟨m,l,d⟩,z⟩ := w.rank h g u hu (safe.contains _ fun i pos =>
    cover i ((c.positive_trigger ..).mp pos))
  exact ⟨⟨m,l.trans cost,d⟩,fun t ht => (z t ht).trans
    (mul_le_mul_of_nonneg_left cost ht.le)⟩


variable {Y : A.Rig}

def Adjoins (a : X.Arrow Y) (t : X.farm.param.Touch) (s : Y.farm.param.Touch) :=
  ptMap a.farmMap.map s.center = t.center

structure Cordon (A : Ordnance S) (c : (X : A.Rig) → X.farm.Crop) : Prop where
  honest (X : A.Rig) : (c X).Honest
  closed (X : A.Rig) (I) : IsClosed (district X (c X) I)
  stable (X : A.Rig) (I) : X.farm.special.gd.Stable (district X (c X) I)
  zone (X : A.Rig) (d) : X.zone d = district X (c X) {i | 0 < ((c X).row i).eval d}
  eval {X Y : A.Rig} (a : X.Arrow Y) (i s) : Adjoins a ((c X).row i) s → ∀ d,
    s.eval (a.transplant.fee d) = ((c X).row i).eval d
  push {X Y : A.Rig} (a : X.Arrow Y) (i r) :
    (∀ j, Adjoins a ((c X).row i) ((c Y).row j) →
      0 ≤ (c Y).load (EPicR.pull a.transplant.map r) j) →
    0 ≤ (c X).load r i

namespace Cordon

variable {c} (u : Cordon A c)
include u

open scoped _root_.Topology in
private lemma lim {i r} (K) (h : ∀ e : ℝ, 0 < e → 0 ≤ (c X).load (r + e • K) i) :
    0 ≤ (c X).load r i := by
  have t : Continuous fun e : ℝ => (c X).load (r + e • K) i :=
    (u.honest X).continuous_load ((Pattern.const r).add
      ((Pattern.const K).smul continuous_id')) i
  rw [show r = r + (0:ℝ) • K by simp]
  apply ge_of_tendsto (x := 𝓝[>] (0:ℝ)) t.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with e he using h e he

lemma load {d r} (w : OpenWall X d r) :
    ∀ i, 0 < ((c X).row i).eval d → 0 ≤ (c X).load r i := by
  induction w with
  | seen mild => exact fun _ pos => (u.honest _).load_nonneg (mild _ pos)
  | pull a _ ih =>
    intro i pos
    exact u.push a i _ fun j h => ih j (by rwa [u.eval a i _ h])
  | @approx X d r K _ _ ih =>
    intro i pos
    exact u.lim K fun e h => ih e h i pos

theorem zoned
    (g : A.Armed) : Zoned X (c X) where
  honest := u.honest _
  closed := u.closed _
  stable := u.stable _
  zone := u.zone _
  load := u.load
  fuel {I J} p := by
    constructor
    · intro d cover
      apply p.openWall g
      rw [u.zone]
      rintro x ⟨i,hi,e⟩
      exact ⟨i,cover i hi,e⟩
    · intro i hi
      have : Nonempty A.Rig := ⟨X⟩
      have : IsDirectedOrder A.Rig := ⟨g.upper⟩
      obtain ⟨r,n⟩ := X.existsPositive g
      refine u.lim r fun ε he => ?_
      obtain ⟨Y,k,⟨a⟩⟩ := ((p (J + ε • r)
        (by rw [add_sub_cancel_left]; exact ConvexCone.smul_mem _ he n)).and
        (eventually_ge_atTop X)).exists
      refine u.push a i _ fun j h => (u.honest Y).load_nonneg fun y hy =>
        k a y ⟨i,hi,?_⟩
      rw [← h, ← ptMap_comp]
      have v := hy.map (continuous_ptMap a.farmMap.map)
      rw [← ptMap_comp,←a.farmMap.comm] at v
      exact v

end Cordon

lemma Zoned.safe {C : X.farm.Crop} (z : Zoned X C) (u : X.FuelLaw) {I r}
    (p : X.HasAir (district X C I) (X.onDistrict _ r)) :
    Safe X C I r :=
  z.fuel (u.burn (z.stable _) (z.closed _) p)

lemma Zoned.safe_each {C : X.farm.Crop} (z : Zoned X C) (u : X.FuelLaw) {I : Set C.ι} {r}
    (p : ∀ i ∈ I, X.HasAir (district X C {i}) (X.onDistrict _ r)) :
    Safe X C I r := by
  refine z.fuel (.cover ?_ (fun i : I => u.burn (z.stable _) (z.closed _) (p _ i.2)))
  rintro x ⟨i,hi,e⟩
  exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,_,rfl,e⟩

lemma Zoned.blank {c : Column X} (z : Zoned X c.C) (g h)
    (order : ∀ i, c.level g i ≤ c.level h i) (r) : OpenWall X (g-h) r := by
  refine .seen (Rig.tested_iff.mpr ?_)
  rw [z.zone]
  rintro x ⟨i, hi, _⟩
  have lt : 0 < c.level (g-h) i := mul_pos A.positive hi
  rw [c.level_sub, sub_pos] at lt
  exact False.elim ((order i).not_gt lt)

lemma Column.Story.ascent {c : Column X} {T : Type} {Y : T → Type} {Ω : Type}
    [MeasurableSpace Ω] {a : Assay Y Ω} {q e b} (w : c.Story a q e b)
    (z : Zoned X c.C) (h g) (order : ∀ i, c.level g i ≤ c.level h i)
    (ok : ∀ t ∈ Set.Ioc (0:ℝ) 1, OpenWall X (h-g) (c.polar (g + t • (h-g)))) :
    a.Energy q e (b g) (b h) (c.increase g h) :=
  w.comparison h g order (z.blank g h order _) ok

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
