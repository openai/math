module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Funnel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bakery
public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.RecipeLaw.Recipe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Bare
import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Tip.Dividend

/-!
Compare joint and central crop through RecipeLaw.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle
open AG Space Wall

open _root_.CategoryTheory Canteen
attribute [local instance_reducible] Roster.duo
variable {R : Roster} {S : Shape R} {K I : Type}

theorem Invoice.reward [Fintype K] {P : Layer S} {Y : Farm P} (J : Invoice Y K)
    {κ cap v} (hv : J.stamp.Valid κ (Y.hrz J.w) cap)
    {C : Y.Crop} (hc : C.Honest) (hp : κ * v ≤ ∑ k, (J.ticket k).cash C) :
    J.stamp.Award κ C (Y.hrz J.w) v := by
  let L := Y.hrz J.w
  intro t δ ht hd hz
  have gain (k : K) : δ * (1-δ-δ^2)^C.dim * (t * (J.ticket k).cash C) ≤
      C.delta t L ((J.tip k).lower δ) ((J.tip k).upper δ) := by
    have h := hv.backs k
    have ri : (J.tip k).Ripe L := ⟨h.apex.weak,h.shallow.weak,h.deep.weak⟩
    exact ri.gain hd hz hc ht (fun i => by
      rw [map_sub]
      exact sub_nonneg.mpr (h.good _).shallow_le)
  refine le_trans ?_ (Finset.sum_le_sum (fun k _ => gain k))
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp ht)
    (mul_nonneg hd (pow_nonneg hz C.dim)) using 1
  ring

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]

/-- Reading-rate of a central base. -/
structure Pantry {D : Setting R} {O : Layer S} [NeZero O.level]
    (r : Reading D O) (ν : D.Trace) : Prop where
  orchard : OrchardLaw r ν (r.rate ν)
  balanced : D.Balanced ν
  unit : ν 1 = 1

/-- Reading-rate on the joint that also mints the designated crop.
We hide tax and use skiff.current dimension (bare). -/
structure Vault {A : Ordnance S} (X : A.Rig) [NeZero X.O.level]
    (ν : A.D.Trace) (C : X.farm.Crop) : Prop where
  valid : X.M.skiff.Valid
  store : ∃ μ, OrchardLaw X.r ν μ ∧ C.Minted _ X.M.skiff.current μ
  detect : ∀ d : VDivR X.farm.param, RealCoeff.Rational d →
    (∀ a : X.farm.param.Touch, 0 ≤ a.eval d) → VDivR.Eff d

theorem Vault.honest {A : Ordnance S} {X : A.Rig} [NeZero X.O.level]
    {ν : A.D.Trace} {C : X.farm.Crop} (h : Vault X ν C) : C.Honest := by
  obtain ⟨_,_,hm⟩ := h.store
  exact hm.toDetailed.toHonest

namespace Menu
variable [RecipeLaw S] [Fintype K] [Fintype I]

theorem Prepared.charge {f : Fan S} {w : f.Wrap} {O : Layer S} [NeZero O.level]
    {h : (1 : ℕ∞) ≤ O.level} {m : Menu w h K} {d : f.Dial}
    {D : Setting R} {r : Reading D O} {ν : D.Trace}
    {b : I → Wall.Badge S R.home} {F : FieldOver R.toGround}
    {A : Ordnance S.duo} {X : A.Rig} [NeZero X.O.level] {ν' : A.D.Trace} {C : X.farm.Crop}
    {J : Invoice X.farm K} {s : ∀ i, Stripe (b i).twin A.D}
    {g : I → Serving A.D S.duo F K} {v : ℝ}
    (hm : m.Prepared b) (ba : w.Bakery d) (bk : w.Baked d O h)
    (pa : Pantry r ν) (va : Vault X ν' C)
    (belt : Belt b (fun i => (b i).twin) s O X.O ν ν' v) (hv : 0 ≤ v)
    (hs : ∃ c, ∀ i, m.Seasoned (b i) (g i) c)
    (au : J.Audit X.M.map X.r (fun i => (b i).twin) s g) :
    m.κ * (v * m.target d) ≤ ∑ k, (J.ticket k).cash C := by
  obtain ⟨μ,hr,hC⟩ := va.store
  obtain ⟨c,hs⟩ := hs
  let B := m.down.yachtCrop r ν
  have hB := bk.minted hm.noble r pa.balanced
  have ht : m.target d = B.gross m.gross := by
    dsimp only [B,Menu.gross]
    rw [bk.gross hm.noble r pa.balanced,pa.unit,one_mul]
    rfl
  rw [mul_left_comm, ht]
  refine le_trans (mul_le_mul_of_nonneg_left (hm.pay B hB.toDetailed hB.dim) hv) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ => ?_)
  obtain ⟨e,he⟩ := hm.survey hs au r k
  exact RecipeLaw.cash ba.running (bk.valid hm.noble) va.valid pa.orchard hr hB hC belt he

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Menu
