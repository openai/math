module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.FourPoles
import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.GaussianWidth

/-!
# Four poles, general frequency group

This adapts and reuses OAI.NumberTheory.Transcendence.PeriodRelations.Score.Paint.Pole. See also there
for background and credits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost.Pole.Circle

open Presentation Tensor Tensor.Flat
open scoped Classical

variable {X : Type} (c : AddCommGroup X)

/-- At each corner one frequency plus the common additive checksum. -/
def sendTo (p : X × X) : Table X :=
  let k := p.1 + p.2
  (((p.1,k),(p.1,k)), ((p.2,k),(p.2,k)))

def table [Fintype X] : Table X → ℂ := draw (sendTo c) 1

variable [Fintype X] {v : Profile}

lemma price_mix (hc : PeriodRelations.Score.Conic v) (p : Plane) (R d : ℝ) :
    charge v (target X p (R+d)) (table c) ≤
      charge v (input X p R) (table c) + charge v (base X p d (R+d)) (table c) := by
  have h := charge_mix hc
    ((both X p (-R) (-d) (-(R+d))).prod (both X p R d (R+d)))
    (table c) Prod.fst Prod.snd zero_le_one zero_le_one
  simp only [one_smul, one_mul, Layout.map_prod] at h
  rw [both_sum _ _ _ _ _ (by ring), both_sum _ _ _ _ _ rfl] at h
  simp only [both, line, corner, Layout.map_prod, Layout.map_atom] at h
  exact h

lemma table_ne : table c ≠ 0 := draw_one_ne _

/-! ## Target corners -/

omit [Fintype X] in
lemma decode₁ (q q' : X × X) :
    (q.1 = q'.1 ∧ q.1 + q.2 = q'.1 + q'.2) ↔ q = q' := by
  refine ⟨fun z => Prod.ext z.1 ?_, by rintro rfl; exact ⟨rfl,rfl⟩⟩
  exact add_left_cancel (z.1 ▸ z.2 : q'.1 + q.2 = q'.1 + q'.2)

omit [Fintype X] in
lemma decode₂ (q q' : X × X) :
    (q.2 = q'.2 ∧ q.1 + q.2 = q'.1 + q'.2) ↔ q = q' := by
  rw [add_comm, add_comm q'.1]
  simpa using decode₁ c q.swap q'.swap

open scoped Pointwise in
lemma target_charge (hv : v.Tight) (p : Plane) {r : ℝ} (hr : 0 ≤ r) :
    charge v (target X p r) (table c) = (dist (0 : Plane) p + 2*r) * (2 * size X) := by
  let x : Finset Plane := {0,p}
  let y : Finset Plane := {wall (-r),wall r}
  have hx : x.Nonempty := by simp [x]
  have hy : y.Nonempty := by simp [y]
  rw [table, charge_copy hv _ (hx.add hy) (sendTo c), PeriodRelations.TensorCost.width_add hx hy]
  · unfold x y
    rw [Cap.width_pair, Cap.width_pair, dist_wall, abs_of_nonpos (by linarith),
      size_prod]
    ring
  · intro z q q'
    simp only [target, ends, line, corner, Layout.rel_prod, Layout.rel_atom, sendTo,
      ← imp_and, decode₁, decode₂]
    simp [Finset.mem_add, x, y]
    simp only [or_imp, eq_comm (b := z)]
    exact and_and_and_comm

/-! ## The base -/

def tie (i j k : X) : ℂ := if k = i + j then 1 else 0

omit [Fintype X] in
lemma tie_congr {i j k i' j' k' : X} (hi : i = i') (hj : j = j') (hk : k = k') :
    tie c i j k = tie c i' j' k' := by rw [hi,hj,hk]

lemma base_supply (p : Plane) (d r : ℝ) :
    (loom X p d r).Res (fabric X) (base X p d r) (table c) := by
  refine route _ _
    (fun z => (spoolRow z.1.1 z.2.1, spoolRow z.1.2 z.2.2))
    (fun z => tie c z.1.1.1 z.1.2.2.2 z.2.1.1 * tie c z.1.1.2.2 z.1.2.1 z.2.2.1)
    ?_ ?_ ?_
  · rintro _ _ _ ⟨⟨⟨i,i',_⟩,j,j',_⟩,⟨_,k⟩,_,l⟩
    exact ⟨⟨⟨i,k⟩,i',k⟩, ⟨j,l⟩,j',l⟩
  · refine Layout.Pure.mul (Layout.At.pure (s := wall (-d)) ?_)
      (Layout.At.pure (s := wall d) ?_)
    · exact fun _ _ h => tie_congr c (h.1.1.1 rfl) (h.1.2.2.2 rfl) (h.2.1.1 rfl)
    · exact fun _ _ h => tie_congr c (h.1.1.2.2 rfl) (h.1.2.1 rfl) (h.2.2.1 rfl)
  · intro g
    simp [fabric, read_pair, table, trio, duo, read_emit, tie, Fintype.sum_prod_type]
    rfl

variable {R d h : ℝ}

lemma base_charge (hv : v.Tight) (side : Side) (hh : 0 ≤ h) (hd : 0 ≤ d) (hR : 0 ≤ R) :
    charge v (base X (side.hub h) d (R+d)) (table c) ≤
      (h + 2*d + Real.sqrt ((2*d)^2 + h^2) + 2*R) * size X := by
  -- Two tiny steps from the original (private; see also
  -- Tensor.WireGeometry.Crossing for general tmul_ne).
  have self_ne {Z : Type} {t : Z → ℂ} (h : t ≠ 0) : tmul t t ≠ 0 := by
    obtain ⟨z,hz⟩ := Function.ne_iff.mp h
    exact Function.ne_iff.mpr ⟨(z,z), mul_ne_zero hz hz⟩
  have far (p : Plane) (d e : ℝ) :
      dist (p + wall d) (wall e) = dist p (wall (e-d)) := by
    rw [← dist_add_right p (wall (e-d)) (wall d), add_wall, sub_add_cancel]
  have h₁ : trio X ≠ 0 := draw_one_ne _
  have h₂ : duo X ≠ 0 := draw_one_ne _
  refine (charge_le v (base_supply c _ _ _) (table_ne c)).trans_eq ?_
  rw [loom, fabric, charge_mul _ _ _ (self_ne h₁) (self_ne h₂),
    charge_mul _ _ _ h₁ h₁, charge_mul _ _ _ h₂ h₂]
  have edge (y : ℝ) : dist (wall y) (side.hub h + wall y) = h := by
    rw [dist_comm, far, side.dist_hub_wall, sub_self]
    simp [Real.sqrt_sq hh]
  simp only [trio_charge X hv, duo_charge X hv, perim3, edge]
  simp only [far, side.dist_hub_wall, dist_wall]
  rw [show d - -d = 2*d by ring, show -d - d = -(2*d) by ring,
    show -d - -(R+d) = R by ring, show d - (R+d) = -R by ring,
    abs_neg, abs_neg, abs_of_nonneg hR, abs_of_nonneg (by positivity), neg_sq, add_comm (h^2)]
  ring

open Filter

lemma lower (hv : v.Tight) (hc : PeriodRelations.Score.Conic v) (side : Side) (hh : 0 ≤ h) (hR : 0 ≤ R) :
    (h + 2*R) * size X ≤ charge v (input X (side.hub h) R) (table c) := by
  have e : Tendsto (fun d : ℝ => 2*d) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have limit := (((Side.tends_sq h).comp e).const_sub (h + 2*R)).mul_const (size X)
  rw [sub_zero] at limit
  refine le_of_tendsto limit ?_
  filter_upwards [eventually_ge_atTop 0] with d hd
  have m := (price_mix c hc (side.hub h) R d).trans
    (add_le_add le_rfl (base_charge c hv side hh hd hR))
  rw [target_charge c hv _ (by positivity), ← side.hub_zero,
    side.dist_hub, zero_sub, abs_neg, abs_of_nonneg hh] at m
  dsimp
  linear_combination m

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost.Pole.Circle
