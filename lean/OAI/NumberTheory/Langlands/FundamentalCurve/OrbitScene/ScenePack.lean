module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene.SceneTime
public import OAI.NumberTheory.Langlands.OrbitsLocalization
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Charge packets against place totals. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene

open ArithmeticIntersections Arith _root_.MeasureTheory Set
open WireSys.SubRightAct

variable {B : Base} [B.R.NeutralTensor] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {L : ℝ} {t : Tape B.P L}
    {l : t.Label G} {m : PrimeMotion B.P G}
    (h : OrbitScene l m)

@[expose] def event (v : B.R.Place) (U : Set m.Pt) : Set v.Eval :=
  {e | m.D.restrictSpec e.point ∈ Pt.toPoint '' U}

include h

theorem isOpen_event [SlopeKit B.R] [EvalPointKit B.R] [CompactSpace m.Spec]
    (v : B.R.Place) {U : Set m.Pt} (hU : IsOpen U) :
    IsOpen (event v U) := by
  have ho := Pt.embedding.isOpenMap U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro e ⟨x,hx,he⟩
  exact h.tangent_continuousAt he.symm (ho.mem_nhds ⟨x,hx,he⟩)

variable [SlopeTensor B.R] [TotalOnKit B.R] [EvalPointKit B.R]
    [CompactSpace m.Spec]
    {ι : Type} {V : ι → B.R.Place}
    (hv : Pairwise (fun i j => (V i).Coprime (V j)))
    {w : ℝ} {X : Profile G} (ok : l.SlotOK w X) (hp : 0 < X.mass)

include hv ok hp

theorem charge {x : m.Pt} {U : Set m.Pt} (hU : IsOpen U)
    (hs : ∀ z ∈ tsupport X, z • x ∈ U)
    (M : m.H.C) [IsTorsion M] :
    m.sample.band l x.toPoint 0 X M ≤ residual V ((m.horiz false).realize.toMap.c M) +
      ∑' i, (V i).totalOn (event (V i) U) ((m.horiz false).realize.toMap.c M) := by
  let K : Set m.Spec := (Pt.toPoint '' U)ᶜ
  have hc : IsCompact K := (Pt.embedding.isOpenMap U hU).isClosed_compl.isCompact
  have hb := (h.band.shell ok hp).backing x.toPoint
  refine hb.le_budget (m.horiz false).realize.toMap hv hc ?_ (fun i => (h.isOpen_event _ hU).measurableSet)
    (fun _ _ hy => hy)
  rintro _ ⟨z,hz,rfl⟩ y hy hle
  exact hy ⟨_, hs z hz, h.spec.maximal (z • x) y hle⟩

theorem charge_one {x : m.Pt} {U : Set m.Pt} (hU : IsOpen U) (i : ι)
    (hmiss : ∀ j, j ≠ i → event (V j) U = ∅)
    (hs : ∀ z ∈ tsupport X, z • x ∈ U)
    {M : m.H.C} [IsTorsion M] (hr : residual V ((m.horiz false).realize.toMap.c M) = 0) :
    m.sample.band l x.toPoint 0 X M ≤ (V i).totalOn (event (V i) U) ((m.horiz false).realize.toMap.c M) := by
  refine (h.charge hv ok hp hU hs M).trans_eq ?_
  rw [hr, zero_add, tsum_eq_single i]
  intro j hj
  simp [hmiss j hj, Place.totalOn]

theorem pack (i : ι) {κ : Type} [Fintype κ] (x : κ → m.Pt)
    {U : κ → Set m.Pt} (hU : ∀ k, IsOpen (U k)) (hd : Pairwise (Function.onFun Disjoint U))
    (hmiss : ∀ j, j ≠ i → ∀ k, event (V j) (U k) = ∅)
    (hs : ∀ k, ∀ z ∈ tsupport X, z • x k ∈ U k)
    {M : m.H.C} [IsTorsion M] (hr : residual V ((m.horiz false).realize.toMap.c M) = 0) :
    ∑ k, m.sample.band l (x k).toPoint 0 X M ≤ (V i).total ((m.horiz false).realize.toMap.c M) := by
  have := (m.horiz false).realize.toMap.tor_c M
  let s k := event (V i) (U k)
  have hdisj : Pairwise (Function.onFun Disjoint s) := by
    intro k k' hk
    refine Set.disjoint_left.mpr ?_
    rintro e ⟨y,hy,he⟩ ⟨y',hy',he'⟩
    have eq := Pt.embedding.injective (he.trans he'.symm)
    exact Set.disjoint_left.mp (hd hk) hy (eq ▸ hy')
  calc
    _ ≤ ∑ k, (V i).totalOn (s k) ((m.horiz false).realize.toMap.c M) :=
      Finset.sum_le_sum fun k _ => h.charge_one hv ok hp (hU k) i
        (fun j hj => hmiss j hj k) (hs k) hr
    _ = (V i).totalOn (⋃ k, s k) ((m.horiz false).realize.toMap.c M) := by
      simp only [Place.totalOn, ← Finset.mul_sum]
      rw [integral_iUnion_fintype (fun k => (h.isOpen_event _ (hU k)).measurableSet)
        hdisj (fun _ => ((V i).integrable_loss _).integrableOn)]
    _ ≤ _ := (V i).totalOn_le ..

omit ok hp

theorem hits {x : m.Pt} {M : m.H.C} [IsTorsion M]
    (hr : residual V ((m.horiz false).realize.c M) = 0) (hx : 0 < x M) :
    ∃ (i : ι) (e : (V i).Eval) (z : TimeGroup G),
      m.D.restrictSpec e.point = (z • x).toPoint := by
  obtain ⟨_, ok, hp, -, hb⟩ := h.band.small_pos x.toPoint M hx 0 univ Filter.univ_mem
  have ho := h.spec.orbit x univ isOpen_univ
  have hq := hb.trans_le (h.charge hv ok hp ho (fun z _ => ⟨z, trivial, rfl⟩) M)
  change 0 < residual V ((m.horiz false).realize.c M) + _ at hq
  rw [hr, zero_add] at hq
  by_contra! hn
  apply hq.ne'
  refine Eq.trans (tsum_congr fun i => ?_) tsum_zero
  have he : event (V i) ((fun z : TimeGroup G => z • x) '' univ) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro e ⟨_, ⟨z,-,rfl⟩,he⟩
    exact hn i e z he.symm
  rw [he, Place.totalOn, setIntegral_empty, mul_zero]

end OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene
