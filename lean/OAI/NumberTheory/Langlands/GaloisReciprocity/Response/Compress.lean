module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Graph.Line
public import OAI.NumberTheory.Langlands.Tits.TitsTangent
import OAI.Probability.Langlands.AxialHermitianDirections
import OAI.Probability.Langlands.Cov.TangentLimit
import OAI.NumberTheory.Langlands.CAT0ConeTranslation

/-!
# Compression of graph responses

Relative to the velocity flat of the covariance chart, tangent pairing
with a graph endpoint only sees the subspace spanned by the graph's
auxiliary vectors. Here we give the cross vanishing test and the
consequence (full axial compression) for rank one.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped InnerProductSpace
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response

open Probability.Langlands

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [MetricSpace X] {p : X}

namespace Bath
variable (b : Bath ι p)

/-- Velocity flat of the bath. -/
def velPos (H : Herm ι) := (b.plus H).tangent p

lemma velPos_zero : b.velPos 0 = 0 := by
  rw [velPos, Tits.tangent, b.ray_plus _ zero_le_one, smul_zero, Cov.exp_zero,
    b.pt_one, geoLog_self]

variable [CAT0 X]

lemma velPos_smul {c : ℝ} (hc : 0 ≤ c) (H : Herm ι) :
    b.velPos (c • H) = dilate c (b.velPos H) := by
  rw [velPos, velPos, ← Tits.geoLog_ray _ _ hc, b.ray_plus _ hc,
    Tits.tangent, b.ray_plus _ zero_le_one, neg_smul, one_smul, neg_smul]

lemma dist_velPos (H G : Herm ι) :
    dist (b.velPos H) (b.velPos G) = dist H G := by
  refine tendsto_nhds_unique ((b.plus H).tendsto_tangent_dist (b.plus G) p) ?_
  have h : Tendsto (fun t : ℝ ↦ dist (Cov.exp (t • -H)) (Cov.exp (t • -G)) / t)
      (𝓝[>] 0) (𝓝 (dist H G)) := by
    simpa only [dist_neg_neg] using tendsto_dist_exp_div (-H) (-G)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [b.ray_plus _ ht.le, b.ray_plus _ ht.le, b.dist_pt, smul_neg, smul_neg,
    neg_smul, neg_smul]

lemma dist_velPos_zero (H : Herm ι) : dist (b.velPos H) 0 = ‖H‖ := by
  rw [← b.velPos_zero, b.dist_velPos, dist_zero_right]

lemma pairing_velPos (H G : Herm ι) :
    pairing (b.velPos H) (b.velPos G) = ⟪H, G⟫_ℝ := by
  rw [pairing, b.dist_velPos_zero, b.dist_velPos_zero, b.dist_velPos,
    dist_eq_norm, norm_sub_sq_real]
  ring

lemma tpair_velPos (H G : Herm ι) :
    (b.plus H).tpair (b.plus G) p = ⟪H, G⟫_ℝ :=
  (Tits.tpair_eq ..).trans (b.pairing_velPos ..)

lemma velPos_add (H G : Herm ι) : b.velPos (H + G) = coneAdd (b.velPos H) (b.velPos G) := by
  apply eq_coneAdd <;>
    simp only [b.pairing_velPos, inner_add_left, inner_add_right, real_inner_comm G H] <;>
    linarith

/-- Superlinear form on the velocity flat. -/
def probeV (ξ : Tits X) (H : Herm ι) : ℝ :=
  ξ.tpair (b.plus H) p

variable (ξ : Tits X)

lemma probeV_eq (H) : b.probeV ξ H = pairing (b.velPos H) (ξ.tangent p) :=
  (Tits.tpair_eq ..).trans (pairing_comm ..)

lemma probeV_add (H G) :
    b.probeV ξ H + b.probeV ξ G ≤ b.probeV ξ (H + G) := by
  simp_rw [probeV_eq, velPos_add]
  apply pairing_coneAdd_ge

lemma probeV_smul {c : ℝ} (hc : 0 ≤ c) (H) :
    b.probeV ξ (c • H) = c * b.probeV ξ H := by
  rw [probeV_eq, probeV_eq, velPos_smul _ hc, pairing_dilate _ _ hc]

lemma probeV_zero : b.probeV ξ 0 = 0 := by rw [probeV_eq, velPos_zero, zero_pairing]

lemma probeV_neg (H) : b.probeV ξ H + b.probeV ξ (-H) ≤ 0 := by
  simpa only [add_neg_cancel, probeV_zero] using b.probeV_add ξ H (-H)

lemma probeV_ge_of_pairing (H) :
    pairing ξ (b.plus H) ≤ b.probeV ξ H := Tits.pairing_le_tpair ..

def probeNull : Submodule ℝ (Herm ι) where
  carrier := {H | ∀ c : ℝ, 0 ≤ b.probeV ξ (c • H)}
  zero_mem' c := by rw [smul_zero, probeV_zero]
  add_mem' hx hy c := by rw [smul_add]; exact (add_nonneg (hx c) (hy c)).trans (b.probeV_add ..)
  smul_mem' c _ hx d := by rw [smul_smul]; exact hx _

lemma probeV_congr {H G} (h : H - G ∈ b.probeNull ξ) :
    b.probeV ξ H = b.probeV ξ G := by
  have hp : 0 ≤ b.probeV ξ (H - G) := by simpa using h 1
  have hn : 0 ≤ b.probeV ξ (G - H) := by simpa using h (-1)
  have h1 := b.probeV_add ξ (H - G) G
  have h2 := b.probeV_add ξ (G - H) H
  rw [sub_add_cancel] at h1 h2
  linarith

end Bath

namespace Graph

variable [CAT0 X]
variable {b : Bath ι p} {M : Type} [AddCommGroup M] [Module ℂ M] (g : Graph b M)
variable {n : ℕ} (v : Fin n → M) {x : Fin n → Vec ι}

private lemma adding {Y : Type} [MetricSpace Y] [Zero Y] [CAT0Cone Y]
    (a b c : Y)
    (ha : dist a 0 ^ 2 = 1) (hb : dist b 0 ^ 2 = n) (hc : dist c 0 ^ 2 = n + 1)
    (hac : 1 ≤ pairing a c) (hbc : n ≤ pairing b c) :
    0 ≤ pairing a b := by
  have h := pairing_coneAdd_ge a b c
  have he := pairing_coneAdd_self a b
  rw [pairing_self, pairing_self, pairing_self] at he
  rw [show pairing (coneAdd a b) c = _ from pairing.eq_def _ _] at h
  linarith [sq_nonneg (dist (coneAdd a b) c)]

private lemma nonneg_unit (hx : LinearIndependent ℂ x) {e : Vec ι}
    (he : ‖e‖ = 1) (hy : e ∉ Submodule.span ℂ (Set.range x)) :
    0 ≤ b.probeV (g.ep v x) (Herm.square e) := by
  let Y : Fin (n + 1) → Vec ι := Fin.cons e x
  let w : Fin (n + 1) → M := Fin.cons 0 v
  have hY : LinearIndependent ℂ Y := linearIndependent_finCons.mpr ⟨hx, hy⟩
  have hn : 1 ≤ pairing (b.plus (Herm.square e)) (g.ep w Y) := by
    have heq : g.line (w 0) (Y 0) = b.plus (Herm.square e) := g.aux he
    rw [← heq]
    exact g.nest_line_index w hY 0
  have hn' : n ≤ pairing (g.ep v x) (g.ep w Y) := by
    refine g.nest v hx w hY (fun i ↦ ⟨fun j ↦ if j = i.succ then 1 else 0, ?_⟩)
    simp [ite_smul, w, Y]
  rw [Bath.probeV_eq]
  refine adding (n := n) _ _ ((g.ep w Y).tangent p) ?_ ?_ ?_ ?_ ?_
  · rw [Bath.dist_velPos_zero, Herm.norm_square, he]; norm_num
  · rw [Tits.tangent_speed, g.sq v hx]
  · rw [Tits.tangent_speed, g.sq w hY]; simp
  · rw [Bath.velPos, ← Tits.tpair_eq]
    exact hn.trans (Tits.pairing_le_tpair ..)
  · rw [← Tits.tpair_eq]
    exact hn'.trans (Tits.pairing_le_tpair ..)

private lemma nonneg_square (hx : LinearIndependent ℂ x) {y : Vec ι}
    (hy : y ∉ Submodule.span ℂ (Set.range x)) :
    0 ≤ b.probeV (g.ep v x) (Herm.square y) := by
  have hy' : y ≠ 0 := by rintro rfl; exact hy (Submodule.zero_mem _)
  let e := ‖y‖⁻¹ • y
  have he : ‖e‖ = 1 := by
    simp [e, norm_smul, hy']
  have heq : ‖y‖ • e = y := smul_inv_smul₀ (norm_ne_zero_iff.mpr hy') y
  have h : e ∉ Submodule.span ℂ (Set.range x) := by
    rw [← heq] at hy
    exact fun h ↦ hy (Submodule.smul_of_tower_mem _ _ h)
  rw [← heq, Herm.square_smul_real, Bath.probeV_smul _ _ (sq_nonneg _)]
  exact mul_nonneg (sq_nonneg _) (g.nonneg_unit v hx he h)

private lemma cross_unit (hx : LinearIndependent ℂ x) {y : Vec ι}
    (hy : ‖y‖ = 1) (ho : ∀ i, ⟪x i, y⟫_ℂ = 0) (z : Vec ι) :
    0 ≤ b.probeV (g.ep v x) (Herm.cross y z) := by
  have hn : 0 ≤ b.probeV (g.ep v x) (-Herm.square y) :=
    (g.aux_opp v hx hy ho).trans (Bath.probeV_ge_of_pairing ..)
  let S := Submodule.span ℂ (Set.range x)
  have hnot : y ∉ S := by
    have ha : ∀ w ∈ S, ⟪w, y⟫_ℂ = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem _ hw => obtain ⟨i, rfl⟩ := hw; exact ho i
      | zero => simp
      | add _ _ _ _ h k => rw [inner_add_left, h, k, zero_add]
      | smul _ _ _ h => rw [inner_smul_left, h, mul_zero]
    intro hy'
    have := ha y hy'
    rw [inner_self_eq_one_of_norm_eq_one hy] at this
    exact one_ne_zero this
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), y + t • z ∉ S := by
    have ht : Tendsto (fun t : ℝ ↦ y + t • z) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
      have hc : Continuous (fun t : ℝ ↦ y + t • z) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi _))
    exact ht.eventually (S.closed_of_finiteDimensional.isOpen_compl.mem_nhds hnot)
  have ht : Tendsto (fun t : ℝ ↦ t * b.probeV (g.ep v x) (-Herm.square z))
      (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ht.mul_const (b.probeV (g.ep v x) (-Herm.square z))
  refine le_of_tendsto ht ?_
  filter_upwards [hev, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  have he : Herm.square (y + t • z) + -Herm.square y + t ^ 2 • -Herm.square z =
      t • Herm.cross y z := by
    rw [Herm.square_add, Herm.square_smul_real, Herm.cross_smul_real, smul_neg]
    abel
  apply le_of_mul_le_mul_left _ ht0
  rw [← mul_assoc, ← pow_two, ← Bath.probeV_smul _ _ (sq_nonneg _),
    ← Bath.probeV_smul _ _ ht0.le, ← he]
  exact (le_add_of_nonneg_left
    ((add_nonneg (g.nonneg_square v hx ht) hn).trans (Bath.probeV_add ..))).trans
      (Bath.probeV_add ..)

lemma cross_nullV (hx : LinearIndependent ℂ x) {y : Vec ι}
    (ho : ∀ i, ⟪x i, y⟫_ℂ = 0) (z : Vec ι) :
    Herm.cross y z ∈ b.probeNull (g.ep v x) := by
  by_cases hy : y = 0
  · have : Herm.cross y z = 0 := by
      rw [hy, Herm.cross_comm]
      exact map_zero (Herm.crossRight z)
    rw [this]; exact Submodule.zero_mem _
  let e := ‖y‖⁻¹ • y
  have he : ‖e‖ = 1 := by simp [e, norm_smul, hy]
  have ho' (i) : ⟪x i, e⟫_ℂ = 0 := by
    unfold e
    rw [← Complex.coe_smul, inner_smul_right, ho, mul_zero]
  have heq : ‖y‖ • e = y := smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) y
  rw [← heq, Herm.cross_comm, Herm.cross_smul_real, Herm.cross_comm]
  apply Submodule.smul_mem
  intro c
  rw [← Herm.cross_smul_real]
  exact g.cross_unit v hx he ho' _

lemma tpair_cross_zero (hx : LinearIndependent ℂ x)
    (y z : Vec ι) (ho : ∀ i, ⟪x i, y⟫_ℂ = 0) :
    (g.ep v x).tpair (b.plus (Herm.cross y z)) p = 0 :=
  (b.probeV_congr _ (G := 0) (by rw [sub_zero]; exact g.cross_nullV v hx ho z)).trans
    (b.probeV_zero _)

lemma square_nullV (hx : LinearIndependent ℂ x) {y : Vec ι}
    (ho : ∀ i, ⟪x i, y⟫_ℂ = 0) : Herm.square y ∈ b.probeNull (g.ep v x) := by
  rw [← Submodule.smul_mem_iff _ (show (2 : ℝ) ≠ 0 by norm_num), ← Herm.cross_self]
  exact g.cross_nullV v hx ho y

lemma square_nullV_line (w : M) {x y : Vec ι} (hx : x ≠ 0)
    (ho : ⟪x, y⟫_ℂ = 0) : Herm.square y ∈ b.probeNull (g.line w x) :=
  g.square_nullV _ (linearIndependent_unique_iff.mpr hx) (fun _ ↦ ho)

lemma probeV_compress (w : M) {e : Vec ι} (he : ‖e‖ = 1)
    {c : ℝ} (hc : c ≠ 0) (H : Herm ι) :
    b.probeV (g.line w (c • e)) H =
      b.probeV (g.line w (c • e)) (⟪Herm.square e, H⟫_ℝ • Herm.square e) := by
  refine b.probeV_congr _ ((Submodule.span_le.mpr ?_) (Herm.axial_span he H))
  rintro _ ⟨y, z, ho, rfl⟩
  have he' : e ≠ 0 := by rintro rfl; simp at he
  exact g.cross_nullV _ (linearIndependent_unique_iff.mpr (smul_ne_zero hc he'))
    (fun _ ↦ by rw [← Complex.coe_smul, inner_smul_left, ho, mul_zero]) _

end Graph
end OAI.NumberTheory.Langlands.GaloisReciprocity.Response
