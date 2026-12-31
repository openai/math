module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Basket.AtBase
public import OAI.NumberTheory.Langlands.AG.Cup.Probe

/-! # Booking strokes on a thin shelf -/

public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Basket
open Wall AG Space Cup GD

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O}
variable {m : ℤ} {f : M.space ⟶ O.space} {s : Stroke M.gd}

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
variable {H : Shelf M}

namespace Shelf

@[expose] def gather (H : Shelf M) (s : Stroke M.gd) (m : ℤ) {n} (θ : ECy M.space n) :
    ECy H.W m :=
  ECy.cap (eulerAt s.s H.showM) _ θ

@[expose] def bill (H : Shelf M) (s : Stroke M.gd) (m : ℤ) {n} (θ : ECy M.space n)
    (xs : List (ELine M.special.gd)) : ECy H.C (S.overhead O.level) :=
  ECy.push H.sales (ECy.cap (A.pull H.incl (pack xs)) _ (H.gather s m θ))

variable [ChartDimAPI R.k] [ECyAPI R.k] [CycleAPI R.k] [FlatAPI R.k]
  [TotalChowAPI R.k] [CarrierAPI R.k]
variable (h : H.Stock f s m) {n : ℤ} (hn : n = m + 1) (θ : ECy M.space n)

include h hn

lemma gather_graph : ECy.CapGraph (eulerAt s.s H.showM) θ (H.gather s m θ) :=
  ECy.cap_graph h.lies.charted h.stage.charted
    (PQPProper.of_closedImm h.stage.charted h.lies.charted h.showM).rep h.dim
    (by rw [show n - m = 1 by omega]; exact eulerAt_degree s.L.isLine s.s h.showM.carries h.zeros)
    θ

lemma gather_push :
    ECy.push H.incl (H.gather s m θ) = ECy.cap (eulerAt s.s M.spIncl) m θ := by
  have v : s.zeros ⊆ Set.range (ptMap M.spIncl) := by
    intro _ ha
    obtain ⟨x, rfl⟩ := h.zeros ha
    exact ⟨_, (ptMap_comp ..).symm⟩
  have r : PQPRep M.spIncl :=
    (PQPProper.of_closedImm h.special.charted h.lies.charted h.spIncl).rep
  have g := (gather_graph h hn θ).post h.lies.charted h.special.charted h.stage.charted
    r h.stage.proper rfl
  erw [eulerAt_post s.L.isLine s.s h.showM.carries h.zeros h.spIncl.carries v] at g
  refine ECy.CapGraph.unique h.lies.charted h.special.charted r h.lies.dim g <|
    ECy.cap_graph h.lies.charted h.special.charted r h.lies.dim ?_ θ
  rw [show n - m = 1 by omega]; exact eulerAt_degree s.L.isLine s.s h.spIncl.carries v

variable [Good (pt R.k)] [NeZero O.level]

/-- Ingredients from the wing-meadow orientation. -/
structure Coin (O : Layer S) [NeZero O.level] : Prop where
  qp : PerfectQP (R.meadow (S.Wing O.level))
  dual [Good (R.meadow (S.Wing O.level))] :
    ∃ n, Duality ((R.meadowOp (S.Wing O.level)).eval (ptClass R.k)) n
  click [Good (R.meadow (S.Wing O.level))] :
    (Booth.notch R _).eval ((R.meadowOp (S.Wing O.level)).eval (ptClass R.k)) = ptClass R.k

variable [ChernAPI R.k] {x : S.atlas O.level (baseAlg R.k)} {c : Comb x}
  {p : Pocket O c} {B : Booth M p} {t : Tag H p} {y : O.sp (baseAlg R.k)}
  [Good B.U] [Good B.P] [Good B.F]

lemma cost (coin : Coin O) (hp : p.Fit (O.spIncl.app y)) (ht : t.Fit y) (hb : B.Fit f)
    (xs : List (ELine M.special.gd)) (hm : m = S.overhead O.level + xs.length) :
    B.charge s (xs.map realLine) (hb.slice θ) =
      O.wingBill H.map t.left t.site (H.bill s m θ xs) := by
  have hall : PQPChart B.showM := hp.chart.base h.lies.proper.rep hb.ambient
  have sale : PQPProper H.sales := h.special.proper.base h.sheet
  obtain ⟨Z, u, v, l, a, w, r, link, sa, sb⟩ := tray h ht hb
  have hl := ht.chart.base sale.rep link
  have := hl.good
  have := ht.chart.good
  have := coin.qp.good
  have deg : (A.pull H.incl (pack xs)).HasDegree (m - S.overhead O.level) := by
    rw [show m - S.overhead O.level = (xs.length : ℤ) by omega]
    exact (Probe.degree_prod xs).pull _
  obtain ⟨_, du⟩ := coin.dual
  have pv := (sale.base link).bproper_of_target ht.chart.domain
  unfold Layer.wingBill
  dsimp only
  rw [ht.matchWing, bill, ECy.eval_push sale ht.chart link,
    ECy.cap_id_graph deg _ hl (.id_vert l), gather_graph h hn θ hall r,
    ← here, cost_part du (snip hp ht) coin.click]
  exact cost_tray h hp ht hb pv w r sa sb xs _

end Shelf
section

variable {K : Type} [Field K] {X : Space K} {G : GD X}

lemma lineInduct (P : List G.lineR → Prop)
    (line : ∀ xs : List (ELine G), P (xs.map realLine))
    (add : ∀ (xs : List (ELine G)) ls x y, P (xs.map realLine ++ x :: ls) →
      P (xs.map realLine ++ y :: ls) → P (xs.map realLine ++ (x+y)::ls))
    (smul : ∀ (xs : List (ELine G)) ls (r : ℝ) x, P (xs.map realLine ++ x :: ls) →
      P (xs.map realLine ++ (r • x)::ls))
    (ls) : P ls := by
  suffices ∀ xs : List (ELine G), P (xs.map realLine ++ ls) from this []
  induction ls with
  | nil => simpa
  | cons x ls ih =>
    intro xs
    induction x using RealCoeff.inductionOn with
    | of' p =>
      induction p with | cls L =>
      simpa [realLine] using ih (xs ++ [L])
    | add x y a b => exact add _ _ _ _ a b
    | smul r x a => exact smul _ _ _ _ a

variable [ChowBM K] [Biv (Space K)] [Orientation K] [ChartChow K]
  [ChartedAPI K] [ChartChowAPI K] [ChernAPI K]

lemma hits_append (φ : Probe X) (ls ls' : List G.lineR) :
    Probe.hits φ (ls ++ ls') = Probe.hits (Probe.hits φ ls') ls := by
  induction ls with
  | nil => rfl
  | cons x ls ih => rw [List.cons_append, Probe.hits, Probe.hits, ih]

end

namespace Shelf

variable {n : ℤ}
variable [ChartedAPI R.k] [ChartChowAPI R.k] [ChernAPI R.k]

lemma hits_take (h : H.Stock f s m) (xs : List (ELine M.special.gd))
    (φ : Probe H.W) (ls) {d : ℤ} (hm : m = d + xs.length) (z : ECy H.W m) :
    Probe.hits φ ((xs.map realLine ++ ls).map (linePull H.mapGD)) m z =
      Probe.hits φ (ls.map (linePull H.mapGD)) d
        (ECy.cap (A.pull H.incl (pack xs)) d z) := by
  rw [List.map_append, hits_append]
  let ys := xs.map (fun L => L.pull H.mapGD)
  have e : (xs.map realLine).map (linePull H.mapGD) = ys.map realLine := by
    rw [List.map_map, show ys = _ from rfl, List.map_map]
    exact List.map_congr_left fun _ _ => linePull_tmul _ 1 _
  have g : (ys.map (fun L => c1 L.val)).prod = A.pull H.incl (pack xs) := by
    simp only [ys, List.map_map, pack, map_list_prod]
    exact congrArg _ (List.map_congr_left fun L _ => c1_pull L.val H.incl)
  rw [e]
  exact (Probe.hits_ELine h.stage.charted _ ys (by simpa [ys] using hm) z).trans (by rw [g])

@[expose] def dues (H : Shelf M)
    (μ : Cup.Degree O.spAct.gd (S.overhead O.level)) (s : Stroke M.gd)
    (m : ℤ) (θ : ECy M.space n) (ls : List M.special.gd.lineR) : ℝ :=
  Probe.hits (Probe.pull H.sales (Probe.single (μ.mass H.map)))
    (ls.map (linePull H.mapGD)) m (H.gather s m θ)

lemma dues_lines (h : H.Stock f s m) (μ : Cup.Degree O.spAct.gd (S.overhead O.level))
    (θ : ECy M.space n) (xs : List (ELine M.special.gd)) (hm : m = S.overhead O.level + xs.length) :
    H.dues μ s m θ (xs.map realLine) = μ.mass H.map (H.bill s m θ xs) := by
  rw [dues, ← List.append_nil (xs.map _), hits_take h _ _ _ hm, List.map_nil, Probe.hits]
  change Probe.single _ _ _ = _
  rw [Probe.single_eq]; rfl

end Shelf

variable [ChartDimAPI R.k] [ECyAPI R.k] [CycleAPI R.k] [FlatAPI R.k]
  [TotalChowAPI R.k] [CarrierAPI R.k]
variable [ChernAPI R.k] [Good (pt R.k)] [NeZero O.level] {n : ℤ}

lemma Shelf.readout {D : Setting R} {r : Reading D O} {ν μ} (hr : OrchardLaw r ν μ)
    (h : H.Stock f s m) (coin : Shelf.Coin O) {I : Type} [Fintype I]
    {b : I → Badge S (baseAlg R.k)} (hb : Orchard b O.level)
    (e : Set.range (ptMap H.map) = ptMap O.spBase ⁻¹' (⋃ i, (b i).canopy O.level))
    (hn : n = m+1) (θ : ECy M.space n) (ls : List M.special.gd.lineR)
    (hm : m = S.overhead O.level + ls.length) :
    ∃ g : I → LocallyConstant D.Stone ℝ,
      H.dues μ s m θ ls = ∑ i, ν (g i) / R.Haar.real (b i).stabilizer ∧
      (∀ i d j, j ∈ (b i).stabilizer → g i (MulOpposite.op j • d) = g i d) ∧
      ∀ i d {x : S.atlas O.level (baseAlg R.k)} {c : Comb x} {p : Pocket O c}
        {t : Tag H p} {B : Booth M p} [Good B.U] [Good B.P] [Good B.F],
        p.Fit (O.spIncl.app (r.lands (b i) d)) → t.Fit (r.lands (b i) d) → ∀ h : B.Fit f,
        B.charge s ls (h.slice θ) = g i d := by
  induction ls using lineInduct with
  | line xs =>
    rw [List.length_map] at hm
    obtain ⟨g, hg⟩ := hr.formula hb h.thin e
    rw [H.dues_lines h μ θ xs hm]
    obtain ⟨v, w, z⟩ := hg (H.bill s m θ xs)
    refine ⟨_, v, w, ?_⟩
    intro i d x c p t B _ _ _ hp ht hB
    rw [z i d _ ht.chart _ ht.lands]
    exact H.cost h hn θ coin hp ht hB xs hm
  | add xs ls x y a g =>
    obtain ⟨v, hv, jv, kv⟩ := a (by simpa using hm)
    obtain ⟨w, hw, jw, kw⟩ := g (by simpa using hm)
    refine ⟨fun i => v i + w i, ?_, fun i d j hj => congrArg₂ (·+·) (jv i d j hj) (jw i d j hj), ?_⟩
    · simp only [map_add, add_div, Finset.sum_add_distrib, ← hv, ← hw]
      have q : m = m - xs.length + xs.length := by omega
      simp only [dues, hits_take h _ _ _ q, List.map_cons, map_add, Probe.hits]
      rfl
    · intro i d x c p t B _ _ _ hp ht hB
      change _ = v i d + w i d
      rw [← kv i d hp ht hB, ← kw i d hp ht hB]
      simp only [Booth.charge, List.map_append, List.map_cons, map_add, tax_append_add]
  | smul xs ls r x a =>
    obtain ⟨v, hv, jv, kv⟩ := a (by simpa using hm)
    refine ⟨fun i => r • v i, ?_, fun i d j hj => congrArg (r • ·) (jv i d j hj), ?_⟩
    · simp only [map_smul, smul_eq_mul, mul_div_assoc, ← Finset.mul_sum, ← hv]
      have q : m = m - xs.length + xs.length := by omega
      simp only [dues, hits_take h _ _ _ q, List.map_cons, map_smul, Probe.hits]
      rfl
    · intro i d x c p t B _ _ _ hp ht hB
      change _ = r • v i d
      rw [← kv i d hp ht hB]
      simp only [Booth.charge, List.map_append, List.map_cons, map_smul, tax_append_smul]

end OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Basket
