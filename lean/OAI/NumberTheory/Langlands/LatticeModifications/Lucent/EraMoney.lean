module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Engine
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Price
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Tickets
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Tax
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Mount

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

open Crystal
universe u
variable
  {I : Type u} {U : UFrame I} {v : Viewport U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [Serre.Available.{u}]
  {ι F : Type} [Fintype ι] [Zero F] [SemilatticeInf F]
  {K : Set (ι → ℝ)} {δ : F → ℝ} {X : Aerial C}
  (k : GoodCone K) (dp : ∀ s, 0 ≤ δ s)

include k dp in
private lemma perRack {D : Chart ι F (X.Pic v)} {m mag base : ℝ} (q : Admits v K δ X D m mag base)
    {z g} (zone : CardZone mag K z g) (sub : Metric.closedBall z g ⊆ K) {τ : Type} [Fintype τ]
    (T : Ticket ι F τ) (t : T.In (Metric.closedBall z g)) (i : ι) {a w : ℝ} (ha : 0 < a)
    (hw : a*base < w) {r} (roof : T.Roof r) (hy : r.point ∈ K) :
    (T.less (fun y => w + a * y i)).cost D ≤
      T.cost D + (δ r.score * (m * simplexCall r.point r.fee) - gap (r.bill D) ⊥) := by
  obtain ⟨Y, E, tidy, soft, u, p⟩ := q.adds zone i _ ha w hw
  have eq := tidy.restrict (fun _ h => k.toWing h)
  refine (T.cut t p).trans ((T.slack (region k) (fun j => sub (t j)) u
    (q.tidy.restrict (fun _ h => k.toWing h)) eq roof hy).trans ?_)
  gcongr
  rw [Addr.bill, eq.scale hy]
  exact mul_le_mul_of_nonneg_left (cap_le soft (eq.outline _).toDeclines hy _) (dp _)

variable {J : Type} {V : UFrame J} {P : Depot J}
  {D : ∀ j, P.racks j → Chart ι F (X.Pic v)}
  {m base : ∀ j, P.racks j → ℝ} {mag c : ℝ}
  (e : EraMoney v V P K δ X D m base mag c)

include e

private lemma annual_nonneg : 0 ≤ c :=
  ge_of_tendsto e.total (e.admits.mono fun _ hj => Finset.sum_nonneg fun _ _ => (hj _).nonneg)

include k dp in
private lemma ready :
    ∃ G, (ordinary V P v X).Binds (wing K) D G ∧ Tidy (wing K) δ G ∧ SoftCap K (G 0) c := by
  let A := ordinary V P v X
  have id : A.stridePages D = D := by
    funext j r s z h
    exact congrArg _ (one_mul h)
  obtain ⟨G, f, tidy, soft⟩ := Annual.season (A := A) (D := D) (region_wing k) dp e.total
    (e.admits.mono fun j hj r => ⟨(hj r).tidy, by
      change SoftCap _ _ (m j r * 1 / 1 ^ _)
      rw [one_pow, mul_one, div_one]
      exact (hj r).soft.winged k ((hj r).tidy.outline _).toDeclines (hj r).nonneg⟩)
  rw [id] at f
  exact ⟨G, f, tidy, fun z hz => soft z (k.toWing hz)⟩

variable {G : Chart ι F (ordinary V P v X).packed}
  (f : (ordinary V P v X).Binds K D G) (q : Tidy K δ G) (soft : SoftCap K (G 0) c)
include f q soft

private lemma anchor (ne : 0 < c ∨ K.Nonempty) :
    ∃ z ∈ K, ∀ h, gap (G 0 z h) ⊥ = c * simplexCall z h := by
  rcases (annual_nonneg e).eq_or_lt with hc | hc
  · obtain ⟨z, hz⟩ := ne.resolve_left (not_lt.mpr hc.ge)
    refine ⟨z, hz, fun h => le_antisymm (cap_le soft (q.outline _).toDeclines hz h) ?_⟩
    rw [← hc, zero_mul]
    exact gap_nonneg ..
  obtain ⟨z, hz, lower⟩ := e.anchor hc
  refine ⟨z, hz, fun h => le_antisymm (cap_le soft (q.outline _).toDeclines hz h) ?_⟩
  rcases le_or_gt h 0 with hh|hh
  · rw [call_free _ hh, mul_zero]
    exact gap_nonneg ..
  rw [Snapshot.gap_bot]
  by_contra! bad
  obtain ⟨ε, hε, hlt⟩ := exists_between (div_pos (sub_pos.mpr bad) hc)
  have b : c * simplexCall z h - ε * c ≤ rk (G 0 z h) := by
    refine le_of_tendsto_of_tendsto ((e.total.mul_const _).sub (e.total.const_mul _))
      (f z hz 0 h).rank ?_
    filter_upwards [lower h hh ε hε] with j hj
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun r _ => (hj r).trans_eq (div_one _).symm
  exact (sub_le_comm.mp b).not_gt ((lt_div_iff₀ hc).mp hlt)

include k dp

private lemma era_ticket {z g} (zone : CardZone mag K z g) (sub : Metric.closedBall z g ⊆ K)
    {τ : Type} [Fintype τ] (T : Ticket ι F τ) (t : T.In (Metric.closedBall z g)) (i : ι)
    {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    (T.less (fun y => w + a * y i)).cost G ≤ T.cost G := by
  have tk : T.In K := fun j => sub (t j)
  obtain ⟨y, hy, clear⟩ := anchor e f q soft
    (.inr ⟨z, sub (Metric.mem_closedBall_self zone.1.le)⟩)
  obtain ⟨r, roof, rfl⟩ := T.roof (region k) tk y
  have slack := (((e.total.mul_const (simplexCall r.point r.fee)).const_mul (δ r.score)).sub
    ((f r.point hy r.score r.fee).gap (Annual.files_bot _)))
  rw [q.scale hy r.score, clear, sub_self] at slack
  have hi := (f.cost T tk).add slack
  rw [add_zero] at hi
  refine le_of_tendsto_of_tendsto (f.cost _ tk) hi ?_
  obtain ⟨ε, hε, hlt⟩ := exists_between (div_pos hw ha)
  filter_upwards [e.admits, e.free ε hε] with j hj small
  have par : (ordinary V P v X).mix.par j = 1 := rfl
  simp only [par, div_one]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => perRack k dp (hj l) zone sub T t i ha ?_ roof hy
  rw [mul_comm]
  exact (lt_div_iff₀ ha).mp ((small l).trans_lt hlt)

private lemma era_pays : Pays K G := by
  apply pays_single k q mag e.mag_ge
  intro z g zone sub i a ha w hw τ _ s y hy b r t
  exact era_ticket k dp e f q soft zone sub ⟨s,y,b,r,t⟩ hy i ha hw

omit f q soft

lemma era_money [TangentAPI.{u}] :
    ∃ G, ClearChart K δ G c ∧ (ordinary V P v X).Binds (wing K) D G := by
  obtain ⟨G, files, tidy, soft⟩ := ready k dp e
  have f : (ordinary V P v X).Binds K D G := fun z hz => files z (k.toWing hz)
  have q := tidy.restrict (fun _ h => k.toWing h)
  have eng := TangentAPI.engine k tidy (era_pays k dp e f q soft) dp
  refine ⟨G, eng.touch (annual_nonneg e) soft (fun hc => ?_), files⟩
  obtain ⟨z, hz, h⟩ := anchor e f q soft (.inl hc)
  exact ⟨z, hz, fun b _ => h b⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
