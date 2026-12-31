module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish.HingeBrackish
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WeightAtlas
public import OAI.NumberTheory.Langlands.AG.MorphismsClosedPts

/-!
# Weights on a scope and transfers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish

open AG Space _root_.CategoryTheory

/-!
## A weight chart valid over part of a layer

Following `Wall.WeightAtlas` / `Reading.WeightAtlas.Gauge`, but requiring agreement
only along a specified closed support and at badges.
-/

variable {R : Roster} {S : Shape R} {O : Layer S} {D : Setting R}

/-- Hamel coordinates enough to recover the given list of weights.
To carry out cycle descent over the rationals, use these channels separately. -/
structure Channels {ι : Type} (w : ι → ℝ) where
  J : Type
  [fin : Fintype J]
  L : J → (ℝ →ₗ[ℚ] ℚ)
  c : J → ℝ
  sum (i) : w i = ∑ j, c j * (L j (w i) : ℝ)

attribute [instance] Channels.fin

lemma channels {ι : Type} [Fintype ι] (w : ι → ℝ) : Nonempty (Channels w) := by
  classical
  let b := Module.Free.chooseBasis ℚ ℝ
  let t := Finset.univ.biUnion fun i => (b.repr (w i)).support
  refine ⟨⟨↥t, fun j => b.coord j, fun j => b j, fun i => ?_⟩⟩
  have h : b.repr (w i) ∈ Finsupp.supported ℚ ℚ (t : Set _) :=
    fun _ hj => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩
  refine (b.linearCombination_repr (w i)).symm.trans ?_
  rw [Finsupp.linearCombination_apply_of_mem_supported _ h, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Rat.smul_def, mul_comm]
  rfl

/-- A single étale chart of raw space, with a list of weighted sections. The trace
formula holds when using any badge and tests supported on `P`. -/
structure Weights (r : Reading D O) (P : O.spAct.gd.Pixel) (ν : D.Trace) where
  U : Space R.k
  q : U ⟶ S.atlas O.level
  chart : PQPChart q
  surj : Function.Surjective (ptMap q)
  ι : Type
  [fin : Fintype ι]
  σ : ι → (U ⟶ O.sp)
  over (i) : σ i ≫ O.spBase = q
  w : ι → ℝ
  nonneg (i) : 0 ≤ w i
  ch : Channels w
  formula (b : Badge S R.home) (x : U R.home) (hx : q.app x = b.low O.level)
    (v : O.sp R.home → ℝ) (hv : ∀ y, ratPt y ∉ P.set → v y = 0) :
    ν (r.table b.inspector v) = ∑ i, w i * v ((σ i).app x)

attribute [instance] Weights.fin

namespace Weights

variable {r : Reading D O} {P : O.spAct.gd.Pixel} {ν : D.Trace} (M : Weights r P ν)

lemma component (j : M.ch.J)
    (b : Badge S R.home) (x : M.U R.home) (hx : M.q.app x = b.low O.level)
    (v : O.sp R.home → ℚ) (hv : ∀ y, ratPt y ∉ P.set → v y = 0) :
    M.ch.L j (ν (r.table b.inspector fun y => v y)) =
      ∑ i, M.ch.L j (M.w i) * v ((M.σ i).app x) := by
  rw [M.formula b x hx _ (fun y h => by rw [hv y h, Rat.cast_zero]), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

lemma reconstruct
    (b : Badge S R.home) (x : M.U R.home) (hx : M.q.app x = b.low O.level)
    (v : O.sp R.home → ℚ) (hv : ∀ y, ratPt y ∉ P.set → v y = 0)
    (z : M.ch.J → ℚ)
    (hz : ∀ j, z j = ∑ i, M.ch.L j (M.w i) * v ((M.σ i).app x)) :
    ν (r.table b.inspector fun y => v y) = ∑ j, M.ch.c j * z j := by
  rw [M.formula b x hx _ (fun y h => by rw [hv y h, Rat.cast_zero])]
  simp_rw [hz, Rat.cast_sum, Finset.mul_sum, Rat.cast_mul, ← mul_assoc]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, ← M.ch.sum]

/-!
## Weighted chart records

As `Reading.WeightAtlas.Gauge`. Averaging gives transport of cycles from a piece X
over P to Y over the raw atlas, in each of finitely many rational channels.
Here P sits in O over the atlas. Key intermediate space is T, the
base change of O to Y. Picture:

```
X --u-> T --a-> Y
|       |       |
f       t       g
|       |       |
v       v       v
P ----> O ----> atlas
```

From a cycle on X, first push to T. To transfer down `a`, over the
weighted chart `q : U → atlas`, just take the weighted sum over the
sections. The record (`Gauges`) demands a cycle already downstairs
agreeing with this average upstairs, for every channel.
-/

variable {X Y T : Space R.k}

/-- Assuming the right square is cartesian, this records the base-changed sections
on `V := U ×_atlas Y`. -/
structure Wheel (t : T ⟶ O.sp) (g : Y ⟶ S.atlas O.level) (a : T ⟶ Y) where
  V : Space R.k
  l : V ⟶ M.U
  v : V ⟶ Y
  sq : IsPullback l v M.q g
  s : M.ι → (V ⟶ T)
  lifted (i) : IsPullback l (s i) (M.σ i) t
  over (i) : s i ≫ a = v
  etale (i) : Etale (s i)

variable [ChowBM R.k] [ChartChow R.k] {n : ℤ}

def Gauges (t : T ⟶ O.sp) (g : Y ⟶ S.atlas O.level) (a : T ⟶ Y)
    (z : ECy T n) (w : M.ch.J → ECy Y n) : Prop :=
  ∃ h : M.Wheel t g a, ∀ j, ECy.pull h.v (w j) =
    ∑ i, M.ch.L j (M.w i) • ECy.pull (h.s i) z

/-- Cycle transport for the diagram above (with `u` closed). -/
def Transfers (f : X ⟶ P.space) (g : Y ⟶ S.atlas O.level) (p : X ⟶ Y)
    (z : ECy X n) (w : M.ch.J → ECy Y n) : Prop :=
  ∃ (T : Space R.k) (t : T ⟶ O.sp) (a : T ⟶ Y) (u : X ⟶ T),
    IsPullback t a O.spBase g ∧ ClosedImm u ∧
    u ≫ t = f ≫ P.inc ∧ u ≫ a = p ∧
    M.Gauges t g a (ECy.push u z) w

end Weights

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish
