module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Resolve
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Rectangle
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.BalanceBasic
import OAI.NumberTheory.Langlands.RankAdapters

/-!
# Building mixers: sparks and fuel
-/

@[expose] public section

noncomputable section

/-!
## From local rules to a Mixer

A message for one vertex may be assembled from pieces, one per place.
If this system has a throughput estimate, we package it as a Mixer.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Finset

variable {V ι Ω L : Type*} [Fintype V] [SemilatticeSup L] [OrderBot L]
variable (piece : ι → V → L → ℝ → Prop)
variable (color : ι → V → Ω)

/-- The message can be obtained by joining pieces. -/
def Blend (i : ι) (s : Set Ω) (y : L) (a : ℝ) : Prop :=
  ∃ (x : V → L) (p : V → ℝ),
    y = univ.sup x ∧ a = ∑ v, p v ∧ ∀ v,
    piece i v (x v) (p v) ∧ (color i v ∉ s → x v = ⊥ ∧ p v = 0)

variable {piece color}
variable {i : ι} {s t : Set Ω} {y z : L} {a b : ℝ}

lemma Blend.mono (h : Blend piece color i s y a) (hst : s ⊆ t) :
    Blend piece color i t y a := by
  obtain ⟨x, p, rfl, rfl, hx⟩ := h
  exact ⟨x, p, rfl, rfl, fun v => ⟨(hx v).1, fun hv => (hx v).2 (fun h => hv (hst h))⟩⟩

lemma Blend.union (h : Blend piece color i s y a) (h' : Blend piece color i t z b)
    (hd : Disjoint s t) :
    Blend piece color i (s ∪ t) (y ⊔ z) (a + b) := by
  obtain ⟨x, p, rfl, rfl, hx⟩ := h
  obtain ⟨x', p', rfl, rfl, hx'⟩ := h'
  refine ⟨fun v => x v ⊔ x' v, fun v => p v + p' v, ?_, sum_add_distrib.symm, fun v => ?_⟩
  · exact (Finset.sup_sup ..).symm
  dsimp only
  by_cases hs : color i v ∈ s
  · obtain ⟨h0, h1⟩ := (hx' v).2 (Set.disjoint_left.mp hd hs)
    rw [h0, h1, sup_bot_eq, add_zero]
    exact ⟨(hx v).1, fun hv => (hv (Or.inl hs)).elim⟩
  · obtain ⟨h0, h1⟩ := (hx v).2 hs
    rw [h0, h1, bot_sup_eq, zero_add]
    exact ⟨(hx' v).1, fun hv => (hx' v).2 (fun h => hv (Or.inr h))⟩

/-- Blend a joint message by place. -/
lemma blend_sup {κ : Type*} (u : Finset κ) (X : κ → V → L) (p : κ → V → ℝ)
    (h : ∀ v,
      let y := u.sup fun j => X j v
      let a := ∑ j ∈ u, p j v
      piece i v y a ∧ (color i v ∉ s → y = ⊥ ∧ a = 0)) :
    Blend piece color i s (u.sup fun j => univ.sup (X j)) (∑ j ∈ u, ∑ v, p j v) :=
  ⟨_, _, Finset.sup_comm .., sum_comm, h⟩

variable (piece) [Fintype ι] (r : L → ℝ) (m : ι → ℝ)

structure Mixes (e : ℝ) : Prop where
  zero (i v) : piece i v ⊥ 0
  estimate {X : ι → V → L} {p : ι → V → ℝ} :
    (∀ i v, piece i v (X i v) (p i v)) →
      |r (univ.sup fun i => univ.sup (X i)) - ∑ i, min (m i) (∑ v, p i v)| ≤ e

namespace Mixes

variable {piece r m} {e : ℝ} (h : Mixes piece r m e)
include h

lemma relax {ε} (he : e ≤ ε) : Mixes piece r m ε where
  zero := h.zero
  estimate hp := (h.estimate hp).trans he

lemma blend {Y : ι → L} {p : ι → ℝ} (hy : ∀ i, Blend piece color i s (Y i) (p i)) :
    |r (univ.sup Y) - ∑ i, min (m i) (p i)| ≤ e := by
  choose X q hX hq hp using hy
  rw [funext hX, funext hq]
  exact h.estimate (fun i v => (hp i v).1)

variable (color)

def mixer : Mixer Ω r m e where
  accepts := Blend piece color
  empty i s := ⟨fun _ => ⊥, fun _ => 0, by simp, by simp,
    fun v => ⟨h.zero i v, fun _ => ⟨rfl, rfl⟩⟩⟩
  mono hst hy := hy.mono hst
  union hd hy hz := hy.union hz hd
  estimate := h.blend

end Mixes

variable {r m} {e : ℝ}

def Mixer.relax (M : Mixer Ω r m e) {ε} (he : e ≤ ε) : Mixer Ω r m ε where
  accepts := M.accepts
  empty := M.empty
  mono := M.mono
  union := M.union
  estimate hp := (M.estimate hp).trans he

def Mixer.emptyOnly (hr : r ⊥ = 0) (hm : ∀ i, 0 ≤ m i) (he : 0 ≤ e) : Mixer Ω r m e where
  accepts _ _ x a := x = ⊥ ∧ a = 0
  empty _ _ := ⟨rfl, rfl⟩
  mono _ hy := hy
  union := by
    rintro _ _ _ _ _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨sup_idem _, zero_add _⟩
  estimate := by
    rintro X p hp
    rw [show X = fun _ => ⊥ from funext fun i => (hp i).1,
      show p = fun _ => 0 from funext fun i => (hp i).2]
    simpa [hr, min_eq_right (hm _)]

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

/-!
## Edges as messages

An edge is made up of "sparks" by place. Here is all the combinatorial
bookkeeping for reading edge selections as valid messages in mixers
built by local rules. This includes a criterion for high-side pieces
based on predecessor rays. Also detection: if place shares are as
expected on one side, and edges are valid messages on that side, then the
square is bright (has the required total rank, with little excess weight).
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Finset Function Real Restr

variable {V A G L ι κ : Type} [Fintype V] [Fintype A] [Fintype ι]
variable {C : Ac} [Abel C] [Measured C]
variable (D : Diagram C V A G) (W : World V A G) (x : A → ℝ) (a : V → ℝ) (lab : G → L)
variable (P : Route V L) (Q : Meshed L ι) (U : Meshed L κ)

def spark (z : Q.Vert) (h : U.Vert) (v : V) : Sb (D.box x a) :=
  ray D W x a (Q.lowOrd P.d) (mask lab Q z) v (P.plan Q U z h v)

/-- All sparks at one place going to one high vertex. -/
def flash (h : U.Vert) (v : V) : Sb (D.box x a) :=
  univ.sup fun z => spark D W x a lab P Q U z h v

def flashWeight (h : U.Vert) (v : V) : ℝ :=
  ∑ z, P.portion Q U z h v

def Route.lowColor (z : Q.Vert) (v : V) : ℝ × L :=
  ((Q.seg z).lo - P.logP v, P.frob v (Q.label z))

def Route.highColor (h : U.Vert) (v : V) : ℝ × L :=
  ((U.seg h).lo + P.logP v, (P.frob v).symm (U.label h))

/-- The piece predicate accepts each spark. -/
def Catches (p : Q.Vert → V → Sb (D.box x a) → ℝ → Prop) : Prop :=
  ∀ ⦃z h v⦄, P.Link Q U z h v →
    p z v (spark D W x a lab P Q U z h v) (P.portion Q U z h v)

/-- The predicate accepts entire flashes from predecessors. -/
def Receives (p : U.Vert → V → Sb (D.box x a) → ℝ → Prop) : Prop :=
  ∀ ⦃h v⦄, P.Pred Q.toSide U h v →
    p h v (flash D W x a lab P Q U h v) (flashWeight P Q U h v)

namespace Contact

variable {D W x a lab P Q U}
variable (c : Contact D W x lab P Q U)
include c

omit [Fintype ι] in
lemma spark_zero {z h v} (hn : ¬ P.Link Q U z h v) :
    spark D W x a lab P Q U z h v = ⊥ := by
  rw [spark, Route.plan, ite_eq_right hn]
  exact c.diagram.ray_bot c.horiz le_rfl

lemma pred_flash {h v} (cut : P.LowCut Q U)
    (b : P.Pred Q.toSide U h v)
    {d : ℝ} (hd : ∀ z, P.Link Q U z h v → d ≤ P.depth Q U.toSide z v)
    (hw : 0 ≤ Q.lowOrd P.d) :
    ray D W x a (Q.lowOrd P.d) (predMask W lab U h v) v d ≤ flash D W x a lab P Q U h v := by
  classical
  have hm : predMask W lab U h v ≤ ({z | P.Link Q U z h v} : Finset _).sup (mask lab Q) :=
    c.predMask_cover b c.low cut fun z hz => by simpa
  refine c.diagram.ray_cover_le (c.ordinary b.active) c.horiz hw
    (c.pred_short ..) hm (fun z _ => c.low_short z) ?_
  intro z hz
  have l := (mem_filter.mp hz).2
  exact le_sup_of_le (mem_univ z) (c.diagram.ray_depth c.horiz ((hd z l).trans_eq l.plan.symm))

section

variable [Finite L]

lemma flash_le {t} (hc : P.Covers Q.toSide U.toSide t) (h v) :
    flash D W x a lab P Q U h v ≤ vertex D W x a lab (U.highOrd P.H) U t h :=
  Finset.sup_le fun z _ => (ray_le_row ..).trans (c.edge_right hc z h)

omit [Fintype ι] in
lemma spark_rank [Finite G] (z h v) :
    rk (spark D W x a lab P Q U z h v) ≤ P.portion Q U z h v := by
  by_cases l : P.Link Q U z h v
  · rw [l.portion_depth c.low, ← c.mass_mask c.low, c.weights, ← l.plan]
    exact c.diagram.ray_rank c.ord_pos.le (c.low_short z) (c.plan_nonneg z h v)
  · rw [c.spark_zero l, Sb.rk_bot, Route.portion_zero l]

lemma flash_rank [Finite G] (h v) :
    rk (flash D W x a lab P Q U h v) ≤ flashWeight P Q U h v :=
  ((isRank_rk (Sb.rk_bot _)).finset_sup_le ..).trans <|
    sum_le_sum fun z _ => c.spark_rank z h v

lemma credit {h v} (cut : P.LowCut Q U) (b : P.Pred Q.toSide U h v) :
    flashWeight P Q U h v ≤ U.breadth (U.highOrd P.H) h *
      (W.n v * (Q.lowOrd P.d * exp (U.seg h).hi * W.L v)) := by
  have hw := c.ord_pos
  have hl := c.logP_pos _ b.active
  have hn := c.npos v
  have hf : P.factor Q.toSide U.toSide * Q.lowOrd P.d ≤ Q.lowOrd P.d :=
    mul_le_of_le_one_left hw.le c.factor_le
  rw [flashWeight, b.sum_portion c.low c.high cut, c.high.highMass_eq, mul_comm P.d,
    mul_assoc, Route.highShare_mul, ← c.weights, ← c.logs _ b.active]
  apply mul_le_mul_of_nonneg_left _
    (c.high.breadth_nonneg (c.high.highOrd_pos c.H_pos).le h)
  rw [mul_right_comm (Q.lowOrd P.d)]
  gcongr
  exact (c.high.seg_pos h).rep_mem.2.le

end

variable {e : ℝ}

omit [Fintype ι] in
lemma low_blend {p} (g : Catches D W x a lab P Q U p) (g0 : ∀ z v, p z v ⊥ 0)
    (z) (J : Finset U.Vert) :
    Blend p (P.lowColor Q) z U.region (J.sup (edge D W x a lab P Q U z))
      (∑ h ∈ J, P.weight Q U z h) := by
  apply blend_sup J (spark D W x a lab P Q U z) (P.portion Q U z)
  intro v
  dsimp only
  by_cases hy : ∃ h ∈ J, P.Link Q U z h v
  · obtain ⟨h, hh, l⟩ := hy
    have he : (J.sup fun i => spark D W x a lab P Q U z i v) =
        spark D W x a lab P Q U z h v := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
      swap
      · exact le_sup (f := fun i => spark D W x a lab P Q U z i v) hh
      by_cases m : P.Link Q U z i v
      · rw [l.unique m c.low c.high]
      · rw [c.spark_zero m]
        exact bot_le
    rw [he, sum_eq_single_of_mem h hh
      (fun i _ hne => Route.portion_zero (fun m => hne (m.unique l c.low c.high)))]
    have hv : P.lowColor Q z v ∈ U.region :=
      (Route.mem_lowStar.mp (l.mem_lowStar c.high (c.low.seg_pos z).lo_mem)).2
    exact ⟨g l, fun hn => (hn hv).elim⟩
  · have hn h hh : ¬ P.Link Q U z h v := fun l => hy ⟨h, hh, l⟩
    rw [(Finset.sup_eq_bot_iff ..).mpr (fun h hh => c.spark_zero (hn h hh)),
      sum_eq_zero (fun h hh => Route.portion_zero (hn h hh))]
    exact ⟨g0 z v, fun _ => ⟨rfl, rfl⟩⟩

lemma high_blend {p} (g : Receives D W x a lab P Q U p) (g0 : ∀ h v, p h v ⊥ 0)
    (back : P.HighCut Q.toSide U)
    (h) (J : Finset Q.Vert)
    (hall : ∀ v z z', P.Link Q U z h v → z ∈ J → P.Link Q U z' h v → z' ∈ J) :
    Blend p (P.highColor U) h Q.region (J.sup fun z => edge D W x a lab P Q U z h)
      (∑ z ∈ J, P.weight Q U z h) := by
  apply blend_sup J (fun z => spark D W x a lab P Q U z h) (fun z => P.portion Q U z h)
  intro v
  dsimp only
  by_cases hy : ∃ z ∈ J, P.Link Q U z h v
  · obtain ⟨z, hz, l⟩ := hy
    have he : (J.sup fun i => spark D W x a lab P Q U i h v) =
        flash D W x a lab P Q U h v := by
      refine le_antisymm (sup_mono (subset_univ J)) (Finset.sup_le fun i _ => ?_)
      by_cases m : P.Link Q U i h v
      · exact le_sup (f := fun j => spark D W x a lab P Q U j h v) (hall v z i l hz m)
      · rw [c.spark_zero m]
        exact bot_le
    rw [he, sum_subset (subset_univ J)
      (fun i _ hn => Route.portion_zero (fun m => hn (hall v z i l hz m)))]
    have b := l.pred c.low back
    have hv : P.highColor U h v ∈ Q.region :=
      (Route.mem_highStar.mp (b.mem_highStar (c.high.seg_pos h).lo_mem)).2
    exact ⟨g b, fun hn => (hn hv).elim⟩
  · have hn z hz : ¬ P.Link Q U z h v := fun l => hy ⟨z, hz, l⟩
    rw [(Finset.sup_eq_bot_iff ..).mpr (fun z hz => c.spark_zero (hn z hz)),
      sum_eq_zero (fun z hz => Route.portion_zero (hn z hz))]
    exact ⟨g0 h v, fun _ => ⟨rfl, rfl⟩⟩

lemma compatible_low {p} (g : Catches D W x a lab P Q U p)
    (m : Mixes p rk (Q.lowMass P.vol) e) :
    (m.mixer (P.lowColor Q)).Compatible U.region
      (edge D W x a lab P Q U) (P.weight Q U) :=
  c.low_blend g m.zero

variable [Fintype κ]

lemma compatible_high {p} (g : Receives D W x a lab P Q U p)
    (m : Mixes p rk (U.highMass P.vol) e)
    (back : P.HighCut Q.toSide U)
    {α : Type} {k : Q.Vert → α} (hk : P.Coherent Q U k) :
    (m.mixer (P.highColor U)).Compatible Q.region
      (fun h => groupSup k (fun z => edge D W x a lab P Q U z h))
      (fun h => groupSum k (fun z => P.weight Q U z h)) := by
  classical
  intro h J
  rw [sup_groupSup, sum_groupSum]
  refine c.high_blend g m.zero back h _ ?_
  intro v z z' l hz l'
  exact mem_filter.mpr ⟨mem_univ _, hk l l' ▸ (mem_filter.mp hz).2⟩

omit c in
private lemma rain_bounds {I : Type} [Fintype I] {w m : I → ℝ} {T δ : ℝ}
    (hrain : ∀ i, |w i - m i| ≤ m i * δ)
    (ht : ∑ i, m i = T) :
    (∑ i, w i) ≤ T + δ * T ∧ T - δ * T ≤ ∑ i, min (m i) (w i) := by
  rw [← ht, mul_comm, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  refine ⟨sum_le_sum (fun i _ => ?_), sum_le_sum (fun i _ => ?_)⟩
  · exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hrain i)).1
  · have hi := abs_sub_le_iff.mp (hrain i)
    exact le_min (by linarith only [hi]) (sub_le_comm.mp hi.2)

variable {δ : ℝ}

lemma low_bounds (rain : P.LowRain Q.toSide U.toSide δ) (cut : P.LowCut Q U) :
    (∑ z, uncurry (P.weight Q U) z) ≤ P.vol + δ * P.vol ∧
      P.vol - δ * P.vol ≤ ∑ z, min (Q.lowMass P.vol z) (∑ h, P.weight Q U z h) := by
  rw [Fintype.sum_prod_type]
  exact rain_bounds (rain.sum_weight c.vol_pos c.low c.high cut) (c.low.sum_lowMass _)

lemma high_bounds (rain : P.HighRain Q.toSide U.toSide δ)
    (cut : P.LowCut Q U) (back : P.HighCut Q.toSide U) :
    (∑ z, uncurry (P.weight Q U) z) ≤ P.vol + δ * P.vol ∧
      P.vol - δ * P.vol ≤ ∑ h, min (U.highMass P.vol h) (∑ z, P.weight Q U z h) := by
  rw [Fintype.sum_prod_type_right]
  exact rain_bounds (rain.sum_weight c.vol_pos c.low c.high cut back) (c.high.sum_highMass _)

lemma bright_low (rain : P.LowRain Q.toSide U.toSide δ) (cut : P.LowCut Q U)
    {p} (g : Catches D W x a lab P Q U p) (m : Mixes p rk (Q.lowMass P.vol) e) :
    Bright D W lab P x a Q U (δ * P.vol + e) (δ * P.vol) := by
  obtain ⟨ht, hl⟩ := c.low_bounds rain cut
  refine ⟨ht, ?_⟩
  rw [← univ_product_univ, sup_product_left, ← sub_sub]
  refine (sub_le_sub hl le_rfl).trans (sub_le_comm.mpr ?_)
  exact (abs_sub_le_iff.mp (m.blend (fun z => c.low_blend g m.zero z univ))).2

lemma bright_high (rain : P.HighRain Q.toSide U.toSide δ)
    (cut : P.LowCut Q U) (back : P.HighCut Q.toSide U)
    {p} (g : Receives D W x a lab P Q U p) (m : Mixes p rk (U.highMass P.vol) e) :
    Bright D W lab P x a Q U (δ * P.vol + e) (δ * P.vol) := by
  obtain ⟨ht, hl⟩ := c.high_bounds rain cut back
  refine ⟨ht, ?_⟩
  rw [← univ_product_univ, sup_product_right, ← sub_sub]
  refine (sub_le_sub hl le_rfl).trans (sub_le_comm.mpr ?_)
  exact (abs_sub_le_iff.mp (m.blend (fun h =>
    c.high_blend g m.zero back h univ (fun _ _ _ _ _ _ => mem_univ _)))).2

end Contact
end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

/-!
## The local rules

Low: allowed any depth schedule to a bound. Throughput from Rectangle.

High: a piece must provide fuel (predecessor observation) of sufficient
credit. Also require obvious inclusion and rank cap. Throughput from
a burn lemma plus RR. Here we define the burn criterion, specifying the
desired rank lower bound given a supply of fuel. Really this is far more
flexible than just for filling edges of a square. We will prove it by
reverse Frobenius propagation.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Finset Real Restr

variable {V A G L ι κ : Type} [Fintype V] [Fintype A]
variable {C : Ac} [Abel C] [Measured C]
variable (D : Diagram C V A G) (W : World V A G) (x : A → ℝ) (a : V → ℝ) (lab : G → L)
variable (P : Route V L) (Q : Meshed L ι) (U : Meshed L κ)

def LowPiece (B : V → ℝ) (z : Q.Vert) (v : V) (Y : Sb (D.box x a)) (r : ℝ) : Prop :=
  ∃ d ∈ Set.Icc 0 (B v),
    Y = ray D W x a (Q.lowOrd P.d) (mask lab Q z) v d ∧
    r = mass (Q.lowOrd P.d) (mask lab Q z) * (W.n v * d)

/-- Raw depth credit, and burn scale. -/
def raw (h : U.Vert) (v : V) (w : ℝ) : ℝ := w * exp (U.seg h).hi * W.L v

/-- Predecessor of order w, through the required depth,
is contained in Y. -/
structure Fuel (δ : ℝ) (h : U.Vert) (v : V) (Y : Sb (D.box x a)) (w : ℝ) : Prop where
  active : v ∈ P.active
  pos : 0 < w
  large : (U.highOrd P.H)^3 * exp U.I.hi ≤ P.τ^2 * P.vol * w
  small : w ≤ δ * U.highOrd P.H
  pred : ray D W x a w (predMask W lab U h v) v
    ((1 - δ) * raw W U h v (U.highOrd P.H)) ≤ Y

def Supply (δ : ℝ) (Y : Sb (D.box x a)) (w : U.Vert → V → ℝ) : Prop :=
  ∀ h v, w h v = 0 ∨ Fuel D W x a lab P U δ h v Y (w h v)

def allowance (w : U.Vert → V → ℝ) (h : U.Vert) : ℝ :=
  U.breadth (U.highOrd P.H) h * W.dot (fun v => raw W U h v (w h v))

def Burns [Fintype κ] (δ e : ℝ) : Prop :=
  ∀ ⦃Y w⦄, Supply D W x a lab P U δ Y w →
    (∑ h, min (U.highMass P.vol h) (allowance W P U w h)) ≤ rk Y + e

structure HighPiece (t : V → ℝ) (δ : ℝ)
    (h : U.Vert) (v : V) (Y : Sb (D.box x a)) (r : ℝ) : Prop where
  le : Y ≤ vertex D W x a lab (U.highOrd P.H) U t h
  rank : rk Y ≤ r
  fuel : ∃ w, (w = 0 ∨ Fuel D W x a lab P U δ h v Y w) ∧
    r ≤ U.breadth (U.highOrd P.H) h * (W.n v * raw W U h v w)

variable {D W x a lab P Q U}
variable {B t : V → ℝ} {δ e : ℝ}

theorem Rectangle.mixes [Fintype ι] {b}
    (r : Rectangle D W x a (Q.lowOrd P.d) univ (mask lab Q) (Q.lowMass P.vol) b B t e) :
    Mixes (LowPiece D W x a lab P Q B) rk (Q.lowMass P.vol) (16 * e) where
  zero z v := ⟨0, ⟨le_rfl, r.boost v⟩, (r.valid.ray_bot r.width_nonneg le_rfl).symm, by simp⟩
  estimate {X p} h := by
    choose d hd hX hp using h
    have e (z) : (∑ v, p z v) = mass (Q.lowOrd P.d) (mask lab Q z) * W.dot (d z) := by
      simp_rw [hp, World.dot, mul_sum]
    rw [funext fun z => funext (hX z)]
    simp_rw [e]
    exact r.estimate (c := d) (fun z _ v => (hd z v).1) (fun z _ v => (hd z v).2)

omit [Fintype A] in
theorem Burns.relax [Fintype κ] (g : Burns D W x a lab P U δ e) {e'} (he : e ≤ e') :
    Burns D W x a lab P U δ e' :=
  fun _ _ h => (g h).trans (add_le_add le_rfl he)

omit [Fintype A] in
theorem Burns.mixes [Fintype κ] (g : Burns D W x a lab P U δ e)
    (hu : ∀ s, rk (s.sup (vertex D W x a lab (U.highOrd P.H) U t)) ≤
      ∑ h ∈ s, U.highMass P.vol h + e) :
    Mixes (HighPiece D W x a lab P U t δ) rk (U.highMass P.vol) e where
  zero h v := ⟨bot_le, (Sb.rk_bot _).le, 0, .inl rfl, by simp [raw]⟩
  estimate {X p} f := by
    rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
    constructor
    · apply throughput_upper (fun s _ => hu s) (fun h _ => Finset.sup_le fun v _ => (f h v).le)
      exact fun h _ => ((isRank_rk (Sb.rk_bot _)).finset_sup_le ..).trans
        (sum_le_sum fun v _ => (f h v).rank)
    · choose w hw hr using fun h v => (f h v).fuel
      apply le_trans _ (g (w := w) ?_)
      · refine sum_le_sum fun h _ => min_le_min le_rfl ?_
        rw [allowance, World.dot, mul_sum]
        exact sum_le_sum fun v _ => hr h v
      · intro h v
        refine (hw h v).imp_right fun b => { b with pred := b.pred.trans ?_ }
        exact le_sup_of_le (mem_univ h) (le_sup (mem_univ v))

namespace Scale

/-- Trim fraction used in burning. -/
def trim (s : Scale) : ℝ := 4 * (s.R * s.τ)

variable {s : Scale}

lemma Valid.trim_le (h : s.Valid) : s.trim ≤ 1 / 16 := by rw [trim]; linarith only [h.Rτ_tiny]

lemma Valid.τ_trim (h : s.Valid) : s.τ ≤ s.trim := by
  rw [trim]
  linarith only [le_mul_of_one_le_left h.τ_pos.le h.one, h.τ_pos]

lemma Valid.trim_pos (h : s.Valid) : 0 < s.trim := h.τ_pos.trans_le h.τ_trim

end Scale

namespace Contact

variable [Finite G] [Finite L] (c : Contact D W x lab P Q U)
include c

lemma catches
    (hb : ∀ z h v, P.Link Q U z h v → P.depth Q U.toSide z v ≤ B v) :
    Catches D W x a lab P Q U (LowPiece D W x a lab P Q B) := by
  intro z h v l
  rw [spark, l.plan]
  refine ⟨_, ⟨(c.depth_pos _ l.active).le, hb z h v l⟩, rfl, ?_⟩
  rw [l.portion_depth c.low, c.mass_mask c.low, c.weights]

variable (l : P.Low Q.toSide) (u : P.High U.toSide)
include l u

omit [Finite G] in
lemma fuel_depth {z h v} (b : P.Link Q U z h v) :
    (1 - P.trim) * raw W U h v (U.highOrd P.H) ≤ P.depth Q U.toSide z v := by
  let f := P.factor Q.toSide U.toSide
  have hp : 0 ≤ f := c.factor.le
  have hf : 1 - 3 * (P.R * P.τ) ≤ f :=
    Route.factor_lower c.toGood l.toGood (l.ord c.toValid) u
  have he : f * P.η ≤ P.R * P.τ :=
    mul_le_mul (c.factor_le.trans c.one) c.η_le P.η_pos.le c.R_pos.le
  have hb : 1 - P.trim ≤ f * exp (-P.η) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hp)
    rw [Scale.trim]
    linarith only [hf, he]
  rw [raw, ← c.logs _ b.active, Route.depth]
  have hh := u.highOrd_pos c.H_pos
  have hl := c.logP_pos _ b.active
  apply (mul_le_mul_of_nonneg_right hb (by positivity)).trans
  calc
    _ = f * U.highOrd P.H * P.logP v * exp ((U.seg h).hi - P.η) := by
      rw [sub_eq_add_neg, exp_add]; ring
    _ ≤ f * _ * _ * _ := by
      gcongr _ * exp ?_
      have hs := c.fine_high.seg_span h
      rw [Seg.span] at hs
      linarith only [hs, (b.sub_mem (c.low.seg_pos z).rep_mem).1]

lemma receives [Fintype ι]
    (strong : P.Strong Q.toSide U.toSide) (cut : P.LowCut Q U)
    (hc : P.Covers Q.toSide U.toSide t) :
    Receives D W x a lab P Q U (HighPiece D W x a lab P U t P.trim) := by
  intro h v b
  refine ⟨c.flash_le hc h v, c.flash_rank h v, Q.lowOrd P.d,
    .inr ⟨b.active, c.ord_pos, strong, ?_, ?_⟩, c.credit cut b⟩
  · apply (div_le_iff₀ (u.highOrd_pos c.H_pos)).mp
    refine (u.ratio c.toValid (l.ord c.toValid)).trans ?_
    rw [Scale.trim, ← mul_assoc]
    have hr := c.R_pos
    have hp := c.τ_pos
    gcongr
    norm_num
  · exact c.pred_flash cut b (fun _ => c.fuel_depth l u) c.ord_pos.le

end Contact
end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
