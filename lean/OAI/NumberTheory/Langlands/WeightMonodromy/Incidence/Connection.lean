module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route.Thin
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Atlas
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Board

/-!
# Preparing a connection

Package the geometric assumptions for incidence of a pair of sides,
including the case of high erasure with a grouping of low vertices.
A `Board` can prepare many such connections at once. Define the
resulting probability rows; these sum to one under a rain hypothesis
(with small error).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Real Finset

variable {V L ι κ J : Type} [Fintype V]

namespace Route

variable (P : Route V L) (Q : Meshed L ι) (U : Meshed L κ)

structure Connection : Prop where
  low : P.LowChart Q
  high : P.HighChart U
  cut : P.LowCut Q U

/-- Stronger connection, also fit for high erasure, with a
grouping indexed by `J`. -/
structure StrongConnection (k : Q.Vert → J) : Prop extends P.Connection Q U where
  strong : P.Strong Q.toSide U.toSide
  back : P.HighCut Q.toSide U
  coh : P.Coherent Q U k
  unique (z z' h v v') : k z = k z' → P.Overlap Q U z h v → P.Overlap Q U z' h v' →
    P.logP v = P.logP v'

def lowProb [Fintype κ] (z : Q.Vert) : U.Vert → ℝ :=
  toProb (P.weight Q U z)

/-- Aggregated weights for high erasure. -/
def highWeight [Fintype ι] (k : Q.Vert → J) (h : U.Vert) : J → ℝ :=
  groupSum k fun z => P.weight Q U z h

def highProb [Fintype ι] [Fintype J] (k : Q.Vert → J) (h : U.Vert) : J → ℝ :=
  toProb (P.highWeight Q U k h)

variable {P Q U} {k : Q.Vert → J}

lemma lowProb_link [Fintype κ] {z h} (hp : P.lowProb Q U z h ≠ 0) :
    ∃ v, P.Link Q U z h v :=
  exists_link_of_weight_ne fun he => hp (by rw [lowProb, toProb, he, zero_div])

lemma highWeight_link [Fintype ι] {h j} (hp : P.highWeight Q U k h j ≠ 0) :
    ∃ z, k z = j ∧ ∃ v, P.Link Q U z h v := by
  classical
  contrapose! hp
  rw [highWeight, groupSum_apply]
  exact sum_eq_zero fun z hz => of_not_not fun g =>
    let ⟨v, hv⟩ := exists_link_of_weight_ne g
    hp z (mem_filter.mp hz).2 v hv

lemma highProb_link [Fintype ι] [Fintype J] {h j} (hp : P.highProb Q U k h j ≠ 0) :
    ∃ z, k z = j ∧ ∃ v, P.Link Q U z h v :=
  highWeight_link fun he => hp (by rw [highProb, toProb, he, zero_div])

omit [Fintype V] in
lemma Connection.lowGood (h : P.Connection Q U) : Q.Good :=
  h.low.quality.good h.low.low.toGood

omit [Fintype V] in
lemma Connection.highGood (h : P.Connection Q U) : U.Good :=
  h.high.quality.good h.high.high.toGood

lemma Connection.thin (h : P.Connection Q U) (hp : P.Ranged) : P.Thin Q U where
  toRanged := hp
  lo := h.low.low
  hi := h.high.high
  low_part := h.lowGood.partition
  high_part := h.highGood.partition
  low_fine := h.low.quality.fine
  high_fine := h.high.quality.fine

/-- Upgrade to a strong connection using a coarser mesh on the low side. -/
lemma Connection.upgrade (h : P.Connection Q U) (hp : P.Ranged)
    (strong : P.Strong Q.toSide U.toSide)
    {M : Meshed L J} (fine : M.Fine P.η) {k : Q.Vert → M.Vert} (hk : Q.Refines M k)
    (back : P.BackCut M U) :
    P.StrongConnection Q U k where
  toConnection := h
  strong := strong
  back := by rw [hk.side]; exact back.high
  coh := back.coherent hk
  unique z z' _ _ _ he b b' :=
    have g := b'.coarsen_left hk
    hp.unique fine h.high.quality.fine (b.coarsen_left hk) (he.symm ▸ g)

variable [Finite L] {Reg : Finset L → Prop}

lemma Connection.light [Fintype κ] (h : P.Connection Q U)
    (hp : P.Regular Reg) (reg : Reg U.S) (z : Q.Vert) :
    Light P.ε (Q.lowMass P.vol z) (P.weight Q U z) :=
  (h.thin hp.toRanged).light_low (hp.low h.low.low h.high.high reg) h.cut z

lemma StrongConnection.light_high [Fintype ι] [Fintype J]
    (c : P.StrongConnection Q U k)
    (hp : P.Regular Reg) (reg : Reg Q.S) (h : U.Vert) :
    Light P.ε (U.highMass P.vol h) (P.highWeight Q U k h) :=
  (c.toConnection.thin hp.toRanged).light_high (hp.high c.low.low c.high.high reg)
    c.cut c.back k c.unique h

end Route

namespace Board.Modest

variable {P : Route V L} {B : Board} {Q U : Side L} {I : Seg} {a : ℝ}
variable (m : B.Modest) (r : B.R = P.R)
include m r

omit [Fintype V] in
lemma low (hq : P.Low Q) : P.LowChart (B.low Q) :=
  ⟨hq, by
    rw [Scale.η, ← r]
    exact Controlled.low m le_rfl (r.symm ▸ hq.lo) (r.symm ▸ hq.hi)⟩

omit [Fintype V] in
lemma coarse (hq : P.Low Q) : P.LowChart (B.coarse Q) :=
  ⟨hq, by
    rw [Scale.η, ← r]
    exact Controlled.coarse m le_rfl (r.symm ▸ hq.lo) (r.symm ▸ hq.hi)⟩

omit [Fintype V] in
lemma high (hu : P.High U) : P.HighChart (B.high U) :=
  ⟨hu, by
    rw [Scale.η, ← r]
    exact Controlled.high m le_rfl (r.symm ▸ hu.lo) (r.symm ▸ hu.hi)⟩

variable (hp : P.Ranged) (hq : P.Low Q) (hu : P.High U)
include hp hq hu

lemma connect (hi : B.Marks U.I) : P.Connection (B.low Q) (B.high U) :=
  ⟨m.low r hq, m.high r hu, B.cut_low (by rw [r]; exact hp.mem_logs) hi⟩

lemma strong (hs : P.Strong Q U) (hl : B.Marks Q.I) (hi : B.Marks U.I) :
    P.StrongConnection (B.low Q) (B.high U) (B.group Q) :=
  (m.connect r hp hq hu hi).upgrade hp hs (m.coarse r hq).quality.fine
    (B.refines hq.toGood) (B.cut_back (by rw [r]; exact hp.mem_logs) hl)

lemma connectAt (he : U.I = I.shift a) (lo : -(2 * B.R) ≤ I.lo) (hi : I.hi ≤ 2 * B.R)
    (hm : B.Marks I) (ha : a ∈ B.coarseCuts) :
    P.Connection (B.low Q) (B.highAt U I a) := by
  refine ⟨m.low r hq, ⟨hu, ?_⟩, B.cut_lowAt (by rw [r]; exact hp.mem_logs) hm ha⟩
  rw [Scale.η, ← r]
  exact Controlled.highAt m le_rfl he lo hi

lemma strongAt (hs : P.Strong Q U)
    (he : U.I = I.shift a) (lo : -(2 * B.R) ≤ I.lo) (hi : I.hi ≤ 2 * B.R)
    (hl : B.Marks Q.I) (hm : B.Marks I) (ha : a ∈ B.coarseCuts) :
    P.StrongConnection (B.low Q) (B.highAt U I a) (B.group Q) :=
  (m.connectAt r hp hq hu he lo hi hm ha).upgrade hp hs (m.coarse r hq).quality.fine
    (B.refines hq.toGood) (B.cut_backAt (by rw [r]; exact hp.mem_logs) hl ha)

end Board.Modest

/-! ## Average formulas -/

lemma sum_groupSum_mul {A J : Type*} [Fintype A] [Fintype J]
    (k : A → J) (w : A → ℝ) (f : J → ℝ) :
    ∑ j, groupSum k w j * f j = ∑ x, w x * f (k x) := by
  classical
  rw [← univ_sum_groupSum k (fun x => w x * f (k x))]
  refine sum_congr rfl fun j _ => ?_
  rw [groupSum_apply, groupSum_apply, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

private lemma norm_avg {A V : Type*} [Fintype A]
    {w f : A → ℝ} {s : Finset V} {u r g : V → ℝ} {m c : ℝ}
    (hm : 0 < m) (hc : 0 < c)
    (mass : ∑ x, w x = m * ∑ v ∈ s, r v)
    (val : ∑ x, w x * f x = m * ∑ v ∈ s, r v * g v)
    (he : ∀ v, r v = c * u v) :
    ∑ x, toProb w x * f x = (∑ v ∈ s, u v * g v) / ∑ v ∈ s, u v := by
  rw [sum_toProb_mul, val, mass, mul_div_mul_left _ _ hm.ne']
  simp only [he, mul_assoc, ← mul_sum, mul_div_mul_left _ _ hc.ne']

namespace Route

variable {P : Route V L} {Q : Meshed L ι} {U : Meshed L κ} [Finite L]

lemma Connection.low_avg [Fintype κ] (c : P.Connection Q U)
    (hp : P.Ranged) {z : Q.Vert} {s : ℝ} (hs : s ∈ Q.seg z)
    (f : U.Vert → ℝ) (g : V → ℝ) (he : ∀ h v, P.Link Q U z h v → f h = g v) :
    let star := P.lowStar U.toSide s (Q.label z)
    let r v := P.n v * (P.logP v * exp (-P.logP v))
    ∑ h, P.lowProb Q U z h * f h =
      (∑ v ∈ star, r v * g v) / ∑ v ∈ star, r v := by
  apply norm_avg (c.lowGood.lowMass_pos hp.vol_pos z)
    (div_pos (c.thin hp).toOpen.factor c.highGood.horiz_pos)
    (c.cut.sum_weight c.lowGood c.highGood hs)
    (c.cut.test c.lowGood c.highGood hs f g he)
  intro v
  rw [lowShare]; ring

lemma StrongConnection.high_avg [Fintype ι] [Fintype J] {k : Q.Vert → J}
    (c : P.StrongConnection Q U k) (hp : P.Ranged) (h : U.Vert)
    (f : J → ℝ) (g : V → ℝ) (he : ∀ z v, P.Link Q U z h v → f (k z) = g v) :
    let star := P.highStar Q.toSide (U.seg h).rep (U.label h)
    ∑ j, P.highProb Q U k h j * f j =
      (∑ v ∈ star, P.n v * P.logP v * g v) /
        ∑ v ∈ star, P.n v * P.logP v := by
  refine norm_avg (c.highGood.highMass_pos hp.vol_pos h)
    (mul_pos (div_pos (c.toConnection.thin hp).toOpen.factor c.lowGood.vert_pos)
      (exp_pos (U.seg h).rep))
    ((univ_sum_groupSum k _).trans (c.back.sum_weight c.lowGood c.highGood c.cut h))
    ((sum_groupSum_mul k _ f).trans (c.back.test c.lowGood c.highGood c.cut h _ g he)) ?_
  intro v
  rw [highShare]; ring

end Route
end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
