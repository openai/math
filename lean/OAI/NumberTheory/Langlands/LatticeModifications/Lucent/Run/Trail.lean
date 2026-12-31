module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Costs
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Mount
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Rate
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Tax
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Tickets

/-!
Growing samples at a fixed depth and width may append payers in the year.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

open Crystal
universe u
namespace Run
variable {J : Type}
  {I : Type u} {U : UFrame I} {v : Viewport U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [Serre.Available.{u}]
  {ι F : Type} [Fintype ι] [Zero F] [Preorder F]
  {K : Set (ι → ℝ)} {δ : F → ℝ} {X : ℕ → Aerial C}
  {D : ∀ n, Chart ι F ((X n).Pic v)} {c mag base : ℝ}

structure Trail (R : Run J) : Prop where
  depth : Tendsto R.depth R.year.f atTop
  next {P : J → Prop} : (∀ᶠ j in R.year.f, P j) → ∃ i, P i ∧
    ∀ n, ∃ j, P j ∧ R.depth j = R.depth i ∧ R.width j = R.width i ∧ n ≤ R.choice j

def par (R : Run J) (d : ℕ) (j : J) := R.width j * (R.width j / R.depth j) ^ d

omit [Serre.Available] in
lemma par_pos (R : Run J) (d j) : 0 < R.par d j :=
  mul_pos (R.width_pos _) (pow_pos (div_pos (R.width_pos _) (R.depth_pos _)) _)

variable {R : Run J} (k : GoodCone K) (dp : ∀ s, 0 ≤ δ s) (q : Rises v K δ X D c mag base)

omit [Serre.Available] in
private lemma page_rate (R : Run J) (d : ℕ) (j : J) (c : ℝ) :
    c * R.par d j / R.width j ^ (d+1) = c / R.depth j ^ d := by
  have h := R.width_pos j
  have g := R.depth_pos j
  rw [par, div_pow, pow_succ]
  field_simp

set_option backward.isDefEq.respectTransparency.types false in
omit [Serre.Available] in
private lemma depot_sum (R : Run J) {j} (f : R.depot.racks j → ℝ) :
    ∑ r, f r = f () := by
  change ∑ r : Unit, f r = _
  simp

include k dp q in
private lemma start (R : Run J) :
    ∃ G, (R.book v X (Fintype.card ι)).Binds (wing K) (R.pages v X D) G ∧
      Tidy (wing K) δ G ∧ SoftCap (wing K) (G 0) c := by
  let A := R.book v X (Fintype.card ι)
  let B : A.Shelf ι F := fun j _ s z => D (R.choice j) s (R.depth j • z)
  refine Annual.season (A := A) (D := B) (m := fun _ _ => c) (region_wing k) dp ?_
    (.of_forall fun j _ => ?_)
  · simp_rw [depot_sum]; exact tendsto_const_nhds
  refine ⟨depth_tidy (region_wing k) (q.tidy _) (R.depth_pos _), ?_⟩
  change SoftCap _ _ (c * R.par (Fintype.card ι) j / R.width j ^ _)
  rw [page_rate]
  exact depth_cap (region_wing k)
    ((q.soft _).winged k ((q.tidy _).outline _).toDeclines q.coarse) (R.depth_pos _)

variable {τ : Type}

private def raw (T : Ticket ι F τ) (r b : ℝ) : Ticket ι F τ :=
  { T with y := fun i => r • T.y i, b := fun i => b * T.b i }

omit [Serre.Available] [Fintype ι] [Zero F] [Preorder F] in
private lemma raw_cut (T : Ticket ι F τ) {r : ℝ} (hr : 0 < r) (b w a : ℝ) (i : ι) :
    raw (T.less (fun y => w + a * y i)) r b =
      (raw T r b).less (fun y => b*w + (b*a/r) * y i) := by
  unfold raw Ticket.less
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hr.ne', mul_sub,
    mul_add]

variable [Fintype τ]

include k q in
private lemma appender {z g} (zone : CardZone mag K z g) (sub : Metric.closedBall z g ⊆ K)
    (T : Ticket ι F τ) (t : T.In (Metric.closedBall z g)) (i : ι)
    {a w : ℝ} (ha : 0 < a) (j : J) (hw : a*base < w * R.depth j) :
    ∃ n, ∀ l, R.depth l = R.depth j → R.width l = R.width j → n ≤ R.choice l →
      (T.less (fun y => w + a * y i)).cost (R.pages v X D j ()) ≤ T.cost (R.pages v X D l ()) := by
  have hr := R.depth_pos j
  have hb := R.width_pos j
  have price : R.width j * a / R.depth j * base < R.width j * w := by
    rwa [div_mul_eq_mul_div, div_lt_iff₀ hr, mul_assoc, mul_assoc, mul_lt_mul_iff_right₀ hb]
  obtain ⟨n, p⟩ := q.adds (depth_zone k zone hr) i _ (div_pos (mul_pos hb ha) hr) _ price (R.choice j)
  refine ⟨n, fun l h₁ h₂ le => ?_⟩
  change (raw (T.less _) (R.depth j) (R.width j)).cost (D (R.choice j)) ≤
    (raw T (R.depth l) (R.width l)).cost (D (R.choice l))
  rw [h₁, h₂, raw_cut T hr]
  exact (Ticket.cut _ (fun i => depth_ball (t i) hr) p).trans
    (Ticket.le _ (fun i => k.smul_mem hr (sub (t i))) (q.grows le))

include k q in
private lemma funded (trail : R.Trail) {G}
    (h : (R.book v X (Fintype.card ι)).Binds (wing K) (R.pages v X D) G)
    {z g} (zone : CardZone mag K z g) (sub : Metric.closedBall z g ⊆ K)
    (T : Ticket ι F τ) (t : T.In (Metric.closedBall z g)) (i : ι)
    {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    (T.less (fun y => w + a * y i)).cost G ≤ T.cost G := by
  have tk : T.In (wing K) := fun j => k.toWing (sub (t j))
  let L := T.less (fun y => w + a * y i)
  by_contra! bad
  obtain ⟨m, lo, hi⟩ := exists_between bad
  change m < L.cost G at hi
  obtain ⟨j, ⟨price, hj, -⟩, hj'⟩ := trail.next
    ((trail.depth.eventually (eventually_gt_atTop (a*base/w))).and
      (((h.cost L tk).eventually (eventually_gt_nhds hi)).and
        ((h.cost T tk).eventually (eventually_lt_nhds lo))))
  obtain ⟨n, ok⟩ := appender k q zone sub T t i ha j (R := R) (w := w)
    (by rw [mul_comm w]; exact (div_lt_iff₀ hw).mp price)
  obtain ⟨l, ⟨-, -, hl⟩, h₁, h₂, le⟩ := hj' n
  rw [depot_sum] at hj hl
  have pv : R.par (Fintype.card ι) l = R.par (Fintype.card ι) j := by rw [par, h₁, h₂]; rfl
  apply (lt_trans hl hj).not_ge
  change _ / R.par (Fintype.card ι) j ≤ _ / R.par (Fintype.card ι) l
  rw [pv]
  exact div_le_div_of_nonneg_right (ok l h₁ h₂ le) (par_pos ..).le

include k dp q in
lemma harvest (trail : R.Trail) :
    ∃ G, (R.book v X (Fintype.card ι)).Binds (wing K) (R.pages v X D) G ∧
      Tidy (wing K) δ G ∧ SoftCap K (G 0) c ∧ Pays K G := by
  obtain ⟨G, h, tidy, soft⟩ := start k dp q R
  refine ⟨G, h, tidy, fun z hz => soft z (k.toWing hz), ?_⟩
  apply pays_single k (tidy.restrict (fun _ h => k.toWing h)) mag q.mag_ge
  intro z g zone sub i a ha w hw τ _ s y hy b l t
  exact funded k q trail h zone sub ⟨s, y, b, l, t⟩ hy i ha hw

def yieldCost (R : Run J) (D : ∀ n, Chart ι F ((X n).Pic v)) (z : ι → ℝ) (b : ℝ) (j : J) :=
  gap (D (R.choice j) 0 (R.depth j • z) (R.width j * b)) ⊥ / R.par (Fintype.card ι) j

omit [Preorder F] in
lemma yield_limit {G} (h : (R.book v X (Fintype.card ι)).Binds K (R.pages v X D) G)
    {z} (hz : z ∈ K) (b : ℝ) :
    Tendsto (R.yieldCost D z b) R.year.f (𝓝 (gap (G 0 z b) ⊥)) := by
  have t := (h z hz 0 b).gap (Annual.files_bot _)
  simp_rw [depot_sum] at t
  exact t

end Run

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
