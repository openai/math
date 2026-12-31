module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.Watch

/-!
# Paying for vertices and obtaining the strip upper estimate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

open Random
open Filter Topology
open scoped NNReal

variable {T L K V : Type} [AddCommGroup T] [CompleteLattice L] [Ranked L] [CutOK L]


omit [CutOK L] in
/-- Imposing a cut at checks with leakage small. -/
private theorem hedge {I : Instrument T L K} (hi : Live I) (k : K) (R : T → L)
    (W : Finset T) {Y : L} {ε : ℝ} (leak : ∀ z ∈ W, gap (R z) Y ≤ ε) :
    ∃ S ≤ R, (∀ z ∈ W, S z ≤ Y) ∧ I.mass k R ≤ I.mass k S + W.card * ε := by
  classical
  let S (z) := if z ∈ W then R z ⊓ Y else R z
  refine ⟨S,fun z => ?_,fun z hz => ?_,?_⟩
  · unfold S; split <;> simp
  · simp [S,hz]
  refine (hi.law.charge k R S W (by intro z hz; simp [S,hz])).trans
    (add_le_add le_rfl ?_)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun z hz => (gap_mono_left (hi.good.read_le _ _ _) (S z)).trans ?_
  simpa [gap,S,hz] using leak z hz


variable [Infinite T] [Division]

/-- Pay for vertices, via checks and removal by division. -/
private theorem Vigil.cost {I : Instrument T L K} {Y Z : L}
    {H n : ℕ} {m c ε : ℝ} {W : Finset T} (h : Vigil I H n Y Z m c ε W)
    (hi : Live I)
    {J : Type} [Fintype J] (e : J ↪ T) {F : J → L}
    (card : (Fintype.card J : ℝ) ≤ tiles n * m)
    {k : K} (wt : I.wt k = width H n + Fintype.card J)
    (R : T → L)
    (ve : ∀ j, e j ∉ W ∧ R (e j) ≤ F j)
    (leak : ∀ z ∈ W, gap (R z) Y ≤ ε) :
    I.mass k R ≤ tiles n * (c + ε) + ∑ j, (rk (Z ⊓ F j) + ε) + W.card * ε := by
  obtain ⟨S,sub,ok,up⟩ := hedge hi k R W leak
  have small : (I.wt k : ℝ) ≤ tiles n * (H + m) := by
    rw [wt, Int.cast_add, cast_width, Int.cast_natCast, mul_add]
    exact add_le_add le_rfl card
  obtain ⟨A,less,zero,cost⟩ := hi.zeroes k S e
  obtain ⟨l,B,wt',mass,off⟩ := Division.divide hi e k zero
  refine up.trans (add_le_add (cost.trans (add_le_add ?_ ?_)) le_rfl)
  · rw [mass]
    apply h.mass l B (by rw [wt',wt]; simp)
    intro z hz
    rw [(off z (by rintro ⟨j,rfl⟩; exact (ve j).1 hz)).1]
    exact (less z).trans (ok z hz)
  · refine Finset.sum_le_sum fun j _ => ?_
    have hz := h.leakage k S small ok (e j)
    have cut := (hi.good.read_le k S (e j)).trans ((sub _).trans (ve j).2)
    unfold gap at hz
    linarith only [hz,rk_mono (show I.read k S (e j) ⊓ Z ≤ Z ⊓ F j from
      le_inf inf_le_right (inf_le_left.trans cut))]

variable {ι : Type} [Fintype ι]
  {s : ι → ℝ≥0} {r : ι → ℤ} {F : ι → L}
  {I : V → ℕ → Instrument T L K}
  {x y : V} {B H : ℕ}

/-- Budget for one eligible column. -/
theorem Bar.bound
    {d : Draw T s} {W : Finset T} {p : ℕ} {v : ℝ}
    (h : Bar x y I B H r F d W p v)
    {Y Z : L} {t c δ ε : ℝ} (he : 0 ≤ ε)
    (hi : Live (I y d.n))
    (hp : tiles d.n * (t + δ + B) ≤ (p : ℝ))
    (beam : Beam (I x d.n) r F d Y t δ ε W)
    (vigil : Vigil (I y d.n) H d.n Y Z (load (rear s r)) c ε W) :
    v ≤ tiles d.n * (c + payment (rear s r) F Z + (1 + 2*H + load (rear s r))*ε) := by
  obtain ⟨k,R,e,wt,value,ve,shade⟩ := h
  have leak : ∀ z ∈ W, gap (R z) Y ≤ ε := by
    intro z hz
    refine beam _ ?_ z hz _ (shade z hz)
    push_cast
    rw [cast_width]
    linarith only [hp, card_le s d.n]
  have card := card_vertices_le s d.n r
  have cost := vigil.cost hi e card wt R ve leak
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at cost
  have budget :
      (∑ j : Vertex (copies s d.n r) 0, rk (Z ⊓ copies s d.n F j.1)) ≤
        tiles d.n * payment (rear s r) F Z :=
    vertices_le s d.n r (fun i => rk (Z ⊓ F i)) (fun _ => rk_nonneg _)
  linarith only [value,cost,budget,
    mul_le_mul_of_nonneg_right card he, mul_le_mul_of_nonneg_right vigil.count he]

/-- Regularized strip height. -/
def canopy (D E : Degree L) (H a : ℝ) (t : ℝ) : ℝ :=
  H * rk (D.hn.ge t) + E.reg a (D.hn.ge t)

variable [Random.API] [AddCommGroup V] {M : MirrorData L V}
  {U : Filter (Draw T s)}

theorem Realizes.ceiling (h : M.Realizes I) (hu : Sampling s U)
    {a : ℝ} (ha : 0 ≤ a) (high : a + 2*(load (rear s r)+1) ≤ H) :
    Ceiling x y I U B H r F
      (canopy (M.tilted x s F) (M.tilted y (rear s r) F) H a) := by
  intro t δ hd
  let Y := (M.tilted x s F).hn.ge t
  have hy : (M.tilted x s F).IsOpt t Y := (M.tilted x s F).opt_hn_ge _
  let m := load (rear s r)
  obtain ⟨Z,hz⟩ := (M.checked y H Y).exists_isOpt (H - (m+1))
  have hm : 0 ≤ m := load_nonneg _
  have hc : 0 < 1 + 2*H + m := by positivity
  let ε := δ / (1 + 2*H + m)
  have he : 0 < ε := div_pos hd hc
  have exact_err : (1 + 2*H + m)*ε = δ := mul_div_cancel₀ δ hc.ne'
  filter_upwards [h.watch hu r F hy hz hd he, on_draw hu (h.sized y)]
    with d pair sized
  obtain ⟨W,beam,vigil⟩ := pair
  refine ⟨W, ?_⟩
  intro p v hp bar
  refine (bar.bound he.le sized.toLive hp beam vigil).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ exact_err.le) (by positivity)
  have pay := M.payment_bound y (rear s r) F (Y := Y) (H := H) (p := m+1) ha
    (show m ≤ m+1 from le_add_of_nonneg_right zero_le_one)
  rw [NNReal.coe_natCast] at pay
  exact pay high hz

/-- Canopy bound for all sufficiently large horizontal widths,
with arbitrary regularization parameter. -/
def Under (D E : Degree L) (g : ℝ) : Prop :=
  ∀ᶠ B : ℕ in atTop, ∀ a : ℝ, 0 ≤ a → ∃ H : ℝ, a ≤ H ∧
    StripBound (canopy D E H a) B (B * E.total + H * (B * rk (⊤ : L) + D.total) + g)

theorem Realizes.under (h : M.Realizes I) (hM : M.Basic)
    (fin : ∀ i, M.d (y + r i • x) (F i) ≠ ⊥) :
    Under (M.tilted x s F) (M.tilted y (rear s r) F) (M.graphEuler x y s r F) := by
  obtain ⟨U,hu⟩ := API.sampling T h.torsion s
  filter_upwards [h.tide hM hu x y r F fin] with B tide
  intro a ha
  have high : ∀ᶠ H : ℕ in atTop, a + 2*(load (rear s r)+1) ≤ H :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨H,lo,big⟩ := (tide.and high).exists
  exact ⟨H, by linarith only [big,load_nonneg (rear s r)],
    lo.stripBound (h.ceiling hu ha big) hu⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData
