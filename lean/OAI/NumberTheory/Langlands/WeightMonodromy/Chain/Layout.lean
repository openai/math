module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Job
import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Mass

/-!
# Stencil for the chain bend

Choose a net of radii in the core. Fix angular cores and a fine
scale `d`, and large `M`, then much larger `L`, for the barriers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square MT Set

/-- A radial and angular slot. Calibrated for share q and angle c. -/
structure Spot where
  q : ℝ
  c : ℝ

structure Spot.Adds (s t u : Spot) : Prop where
  radial : u.q = s.q + t.q
  angular : u.q * u.c = s.q * s.c + t.q * t.c

namespace Job

variable (J : Job)

structure Fit (s : Spot) : Prop where
  lo : J.α ≤ s.q
  hi : s.q ≤ 1
  ang : |s.c| ≤ 1

lemma Fit.pos {J} {s} (h : Fit J s) : 0 < s.q := J.αpos.trans_le h.lo

def node (j : ℕ) : Spot := ⟨J.share j,J.t.center J.m j⟩
def left : Spot := J.node 0
def right : Spot := ⟨J.β,J.t.θ - Chain.gap J.X⟩
def last : Spot := ⟨1,J.t.θ⟩
def angle := rad J.X
def zone (s : Spot) := J.t.zone s.c J.angle

lemma angle_pos : 0 < J.angle := J.big.rad_pos
lemma angle_le : J.angle ≤ 1 := J.big.ip_one _

lemma zone_left : J.zone J.left = J.anchor := by
  simp [zone,left,node,angle,anchor,strip,Template.strip,breadth]

lemma node_last : J.node J.m = J.last := by
  simp [node,Template.center,last,J.share_last]


lemma node_adds (j : ℕ) : (J.node j).Adds J.right (J.node (j+1)) := by
  have tip (i : ℕ) : (J.node i).q * (J.node i).c =
      J.share i * J.t.θ + (J.m - (i : ℝ)) * J.β * Chain.gap J.X := by
    have a := J.big.weight_pos i
    have b := J.big.weight_pos J.m
    dsimp [node,Template.center,share,β]
    field_simp
  refine ⟨J.share_step j,?_⟩
  rw [tip,tip,J.share_step,Nat.cast_add,Nat.cast_one]
  dsimp [right]
  ring

lemma angle_of {c w : ℝ} (hw : 0 ≤ w) (h : Sector J.face (J.t.zone c w)) : |c| ≤ 1 :=
  have hm : (J.face,c) ∈ J.t.zone c w := J.t.mem_zone.mpr ⟨rfl,by simpa⟩
  abs_le.mpr (h.subset hm).2

lemma fit_node {j} (hj : j ≤ J.m) : J.Fit (J.node j) :=
  ⟨J.α_share j, J.share_le hj, J.angle_of
    (J.big.rad_pos.le.trans (J.big.breadth_lower J.m j)) (J.strip_sec hj)⟩

lemma fit_left : J.Fit J.left := J.fit_node (Nat.zero_le _)
lemma fit_last : J.Fit J.last := by rw [← J.node_last]; exact J.fit_node le_rfl
lemma fit_right : J.Fit J.right :=
  ⟨J.αβ,J.βle,J.angle_of J.angle_pos.le J.drive_sec⟩

/-- Slightly reduce the angular half-width. -/
def γ := (1 - J.ε / 4) * J.angle
def core (s : Spot) := J.t.zone s.c J.γ

lemma γ_pos : 0 < J.γ := mul_pos (by linarith [J.tiny]) J.angle_pos
lemma γ_lt : J.γ < J.angle := mul_lt_of_lt_one_left J.angle_pos (by linarith [J.εpos])

lemma core_sub (s : Spot) : J.core s ⊆ J.zone s := by
  intro a ha
  obtain ⟨haf,hac⟩ := J.t.mem_zone.mp ha
  exact J.t.mem_zone.mpr ⟨haf,hac.trans J.γ_lt.le⟩

structure Leaf (s : Spot) : Prop extends Fit J s where
  sec : Sector J.face (J.zone s)
  mass : |ω.real (J.zone s) - J.V| ≤ Template.drift J.X * J.V

lemma leaf_left : J.Leaf J.left :=
  ⟨J.fit_left,J.zone_left.symm ▸ J.anchor_sec, by rw [J.zone_left]; exact J.ht.mass_anchor J.many⟩

lemma leaf_right : J.Leaf J.right :=
  ⟨J.fit_right,J.drive_sec,J.ht.mass_drive⟩

lemma Leaf.core_mass {J} {s} (h : Leaf J s) :
    (1 - J.ε) * J.V ≤ ω.real (J.core s) := by
  let k := 1 - J.ε / 4
  have kn : 0 ≤ k := by unfold k; linarith [J.tiny]
  have z : J.zone s ⊆ arc := h.sec.subset.trans (face_subset_arc _)
  have δ : 2 * J.angle ≤ J.ε / 32 := by
    have a : 64 * J.angle ≤ J.ε := J.big.mul_ip_le (by norm_num) (by norm_num)
    linarith

  have dist : ∀ x ∈ J.zone s, ∀ y ∈ J.core s, |x.2 - y.2| ≤ J.ε / 32 := by
    intro x hx y hy
    have a := abs_le.mp (J.t.mem_zone.mp hx).2
    have b := abs_le.mp (J.t.mem_zone.mp (J.core_sub s hy)).2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have lo := (Template.mass_zone_ratio (d := s.c) J.angle_pos.le kn z
    ((J.core_sub s).trans z) dist).1
  rw [show 1 - 8 * (J.ε / 32) = k by unfold k; ring] at lo
  have mass : k * J.V ≤ ω.real (J.zone s) := by
    have a : 4 * Template.drift J.X ≤ J.ε :=
      J.big.mul_ip_le (by norm_num) (by norm_num)
    unfold k
    linarith only [(abs_le.mp h.mass).1, mul_le_mul_of_nonneg_right a J.Vpos.le]
  have ksq : 1 - J.ε / 2 ≤ k * k := by
    unfold k; linarith only [sq_nonneg J.ε]
  have kcube : 1 - J.ε ≤ k * k * k := by
    apply le_trans _ (mul_le_mul_of_nonneg_right ksq kn)
    unfold k; linarith only [sq_nonneg J.ε,J.εpos]
  apply (mul_le_mul_of_nonneg_right kcube J.Vpos.le).trans
  rw [mul_assoc (k*k)]
  exact (mul_le_mul_of_nonneg_left mass (mul_nonneg kn kn)).trans lo

/-- Core radii. -/
def coreR := Icc (Real.exp (2*J.margin)) (Real.exp (J.W - 2*J.margin))

lemma coreR_nonempty : J.coreR.Nonempty := by
  have e := mul_le_mul_of_nonneg_right J.tiny J.Wpos.le
  exact nonempty_Icc.mpr (Real.exp_le_exp.mpr (by unfold margin; linarith [J.Wpos]))

lemma coreR_sub : J.coreR ⊆ Icc 1 J.Q :=
  Icc_subset_Icc (Real.one_le_exp (by linarith [J.margin_pos]))
    (Real.exp_le_exp.mpr (by linarith [J.margin_pos]))

/-- Short homotopy time. -/
def τ := J.ε * J.b / J.H

lemma τpos : 0 < J.τ := div_pos (mul_pos J.εpos J.bpos) J.Hpos
lemma τtiny : J.τ ≤ J.ε :=
  (div_le_iff₀ J.Hpos).mpr (mul_le_mul_of_nonneg_left J.b_le J.εpos.le)
lemma τle : J.τ ≤ 1 := J.τtiny.trans (by linarith [J.tiny])
lemma τH : J.τ * J.H = J.ε * J.b := div_mul_cancel₀ _ J.Hpos.ne'

/-- Budget bounding elementary gain requests. -/
def E := J.H * J.Q

lemma Epos : 0 < J.E := mul_pos J.Hpos J.Qpos

end Job

structure Stencil (J : Job) where
  d : ℝ
  dpos : 0 < d
  dangle : J.γ + 10 * d ≤ J.angle
  dtiny : 2 * d ≤ J.τ
  dtarget : ∀ R ∈ J.coreR, Icc (R - 2*d) (R + 2*d) ⊆
    Ioo (Real.exp J.margin) (Real.exp (J.W - J.margin))

  points : Finset ℝ
  good : ∀ i ∈ points, i ∈ J.coreR
  net : ∀ r ∈ J.coreR, ∃ i : points, |r - i.val| ≤ d / 2
  M : ℝ
  Mpos : 0 < M
  high : 2 * J.E ≤ M * (J.α * d)
  L : ℝ
  Lpos : 0 < L
  steep : M ≤ L * d

open Filter Topology in
lemma Job.stencil (J : Job) : Nonempty (Stencil J) := by
  have small {c : ℝ} (hc : 0 < c) (k : ℝ) : ∀ᶠ d in 𝓝[>] 0, k * d < c :=
    (continuous_const.mul continuous_id').continuousWithinAt.eventually
      (gt_mem_nhds (by simpa))
  have l : Real.exp J.margin < Real.exp (2*J.margin) :=
    Real.exp_lt_exp.mpr (by linarith [J.margin_pos])
  have u : Real.exp (J.W - 2*J.margin) < Real.exp (J.W - J.margin) :=
    Real.exp_lt_exp.mpr (by linarith [J.margin_pos])
  obtain ⟨d,hd,hda,hdt,hdl,hdu⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
    ((small (sub_pos.mpr J.γ_lt) 10).and ((small J.τpos 2).and
      ((small (sub_pos.mpr l) 2).and (small (sub_pos.mpr u) 2))))).exists
  obtain ⟨s,hs,hf,hcov⟩ := (show IsCompact J.coreR from isCompact_Icc).finite_cover_balls
    (show 0 < d / 2 by positivity)

  have p := mul_pos J.αpos hd
  let M := 2 * J.E / (J.α * d)
  have hm : 0 < M := div_pos (mul_pos (by norm_num) J.Epos) p
  refine ⟨⟨d,hd,by linarith,hdt.le,?_,hf.toFinset,?_,?_,M,hm,
    (div_mul_cancel₀ _ p.ne').ge,M / d,div_pos hm hd,(div_mul_cancel₀ _ hd.ne').ge⟩⟩
  · rintro R ⟨_,_⟩ r ⟨_,_⟩; constructor <;> linarith
  · exact fun i hi => hs (hf.mem_toFinset.mp hi)
  · intro r hr
    obtain ⟨i,hi,e⟩ := mem_iUnion₂.mp (hcov hr)
    exact ⟨⟨i,hf.mem_toFinset.mpr hi⟩,by simpa [Real.dist_eq] using (Metric.mem_ball.mp e).le⟩

namespace Stencil

variable {J : Job} (P : Stencil J)

lemma one (i : P.points) : 1 ≤ i.val := (J.coreR_sub (P.good _ i.property)).1
lemma bound (i : P.points) : i.val ≤ J.Q := (J.coreR_sub (P.good _ i.property)).2
lemma pos (i : P.points) : 0 < i.val := zero_lt_one.trans_le (P.one i)

lemma charge (i : P.points) {v : ℝ} (hv : v ≤ J.H) : v * i.val ≤ J.E :=
  mul_le_mul hv (P.bound i) (P.pos i).le J.Hpos.le

lemma tiny : P.d ≤ 1 / 1000 := by
  linarith [P.dtiny,J.τtiny,J.tiny]
lemma dle : P.d ≤ 1 := P.tiny.trans (by norm_num)

lemma fee {s} (hs : J.Fit s) : 2 * J.E ≤ P.M * (s.q * P.d) :=
  P.high.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hs.lo P.dpos.le) P.Mpos.le)

lemma budget {s} (hs : J.Fit s) : 2 * J.E ≤ P.M * s.q :=
  (P.fee hs).trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right hs.pos.le P.dle) P.Mpos.le)

lemma small : 1000 * P.M ≤ P.L := by
  linarith only [P.steep,mul_le_mul_of_nonneg_left P.tiny P.Lpos.le]

instance : Nonempty P.points :=
  let ⟨_,hr⟩ := J.coreR_nonempty
  let ⟨i,_⟩ := P.net _ hr
  ⟨i⟩

end Stencil
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
