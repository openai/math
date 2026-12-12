module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.SingleMask
import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.GaussianWidth

/-!
# Four poles price a mask

This provides the lower bound
in single-mask pricing.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.PeriodRelations

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost

open Presentation Tensor Tensor.Flat
open scoped Classical

variable {X Y : Type}

namespace Pole

abbrev Pair (X : Type) := X × X
abbrev Row (X : Type) := Pair X × Pair X
abbrev Table (X : Type) := Row X × Row X

variable (c : Config X)

/-- At each corner one frequency plus the common additive checksum. -/
def sendTo (p : X × X) : Table X :=
  let k := c.xor p.1 p.2
  (((p.1,k),(p.1,k)), ((p.2,k),(p.2,k)))

def table [Fintype X] : Table X → ℂ := draw (sendTo c) 1

variable (X) {S : Type}

def corner (a b : S) : Layout S (Pair X) :=
  (Layout.atom a X).prod (Layout.atom b X)

def line (a b m n : S) : Layout S (Row X) :=
  (corner X a b).prod (corner X m n)

def ends (p : Plane) (r : ℝ) : Layout Plane (Row X) :=
  line X (wall r) (wall r) (p + wall r) (p + wall r)

def target (p : Plane) (r : ℝ) : Layout Plane (Table X) :=
  (ends X p (-r)).prod (ends X p r)

def input (p : Plane) (R : ℝ) : Layout Plane (Table X) :=
  (line X (wall (-R)) (wall 0) (wall (-R)) p).prod
    (line X (wall R) (wall 0) (wall R) p)

def step (p : Plane) (d r : ℝ) : Layout Plane (Row X) :=
  line X (wall d) (wall r) (p + wall d) (wall r)

def base (p : Plane) (d r : ℝ) : Layout Plane (Table X) :=
  (step X p (-d) (-r)).prod (step X p d r)

def both (p : Plane) (R d r : ℝ) : Layout (Plane × Plane) (Row X) :=
  line X (wall R, wall d) (wall 0, wall r) (wall R, p + wall d) (p, wall r)

lemma add_wall (a b : ℝ) : wall a + wall b = wall (a+b) := by
  ext i
  fin_cases i <;> simp

lemma both_sum (p : Plane) (R d r : ℝ) (h : R+d=r) :
    (both X p R d r).map (fun z => z.1 + z.2) = ends X p r := by
  simp [both, line, corner, ends, add_left_comm (wall R) p, add_wall, h]

variable {X} [Fintype X] [Nonempty X] {v : Profile}

lemma price_mix (hc : Score.Conic v) (p : Plane) (R d : ℝ) :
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

omit [Fintype X] [Nonempty X] in
lemma decode₁ (q q' : X × X) :
    (q.1 = q'.1 ∧ c.xor q.1 q.2 = c.xor q'.1 q'.2) ↔ q = q' := by
  refine ⟨fun z => Prod.ext z.1 ?_, by rintro rfl; exact ⟨rfl,rfl⟩⟩
  rw [← c.xor_xor q.1 q.2, z.2, z.1, c.xor_xor]

omit [Fintype X] [Nonempty X] in
lemma decode₂ (q q' : X × X) :
    (q.2 = q'.2 ∧ c.xor q.1 q.2 = c.xor q'.1 q'.2) ↔ q = q' := by
  rw [c.xor_comm, c.xor_comm q'.1]
  simpa using decode₁ c q.swap q'.swap

open scoped Pointwise in
lemma target_charge (hv : v.Tight) (p : Plane) {r : ℝ} (hr : 0 ≤ r) :
    charge v (target X p r) (table c) = (dist (0 : Plane) p + 2*r) * (2 * size X) := by
  let x : Finset Plane := {0,p}
  let y : Finset Plane := {wall (-r),wall r}
  have hx : x.Nonempty := by simp [x]
  have hy : y.Nonempty := by simp [y]
  rw [table, charge_copy hv _ (hx.add hy) (sendTo c), TensorCost.width_add hx hy]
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

/-! ## Input (from the center tile) -/

/-- Center mask in checksum basis, as a matrix. -/
def basis : Matrix X (Port X) ℂ :=
  Matrix.of fun x => draw (Function.uncurry post)
    (fun q => if x = c.xor q.1 q.2 then 1 else 0)

omit [Nonempty X] in
lemma read_basis (x : X) (g) :
    read (basis c x) g =
      ∑ i, ∑ j, if x = c.xor i j then g (post i j) else 0 := by
  change read (draw _ _) _ = _
  rw [read_draw]
  simp [Fintype.sum_prod_type]

omit [Nonempty X] in
lemma face_eq : face c = phaseMat c * basis c := by
  ext x p
  simp only [face, Matrix.mul_apply, phaseMat, basis, Matrix.of_apply, draw, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases e : Function.uncurry post q = p <;> simp [e]

def dispatch (q : X × Port X) : Table X :=
  let i := q.2.1
  let j := q.2.2
  let k := c.xor i.2.1 j.1
  (((i.1,k),(i.1,q.1)), ((j.2.1,k),(j.2.1,q.1)))

lemma input_charge (v : Profile) (p : Plane) (R : ℝ) :
    charge v (input X p R) (table c) ≤
      charge v ((ground X R 0 0).scene p X) (ThermalPrice.vec (face c)) := by
  have e : charge v ((ground X R 0 0).scene p X) (ThermalPrice.vec (face c)) =
      charge v ((ground X R 0 0).scene p X) (ThermalPrice.vec (basis c)) := by
    rw [face_eq, charge, charge, ← Score.rate_plain, ← Score.rate_plain]
    exact congrArg Real.log (Score.rate_rows_unit v p (.zero _)
      (Matrix.mulVec_surjective_iff_isUnit.mp (phase_surj c)) (basis c))
  rw [e]
  refine charge_le v (send (dispatch c) ?_ ?_) (table_ne c)
  · simp only [PortLayout.scene, ground, wiring, PortLayout.prod_bank, PortLayout.atom_bank]
    rintro _ _ _ ⟨k,⟨i,i',_⟩,j',j,_⟩
    exact ⟨⟨⟨i,fun h => congrArg₂ c.xor (i' h) (j' h)⟩,i,k⟩,
      ⟨j,fun h => congrArg₂ c.xor (i' h) (j' h)⟩,j,k⟩
  · intro g
    change read (ThermalPrice.vec (basis c)) (fun q => g (dispatch c q)) = _
    simp only [read_vec, read_basis, table, read_emit, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp
    rfl

/-! ## Base: triangles and wires -/

variable (X)

def trio : Tap X → ℂ := draw (fun x => (x,x,x)) 1

def duo : Pair X → ℂ := draw (fun x => (x,x)) 1

lemma trio_charge (hv : v.Tight) (a b e : Plane) :
    charge v (tri X a b e) (trio X) = perim3 a b e * size X := by
  rw [trio, ← Cap.width_triangle]
  refine charge_copy hv _ (by simp) _ ?_
  simp [tri, or_imp]

lemma duo_charge (hv : v.Tight) (a b : Plane) :
    charge v (corner X a b) (duo X) = dist a b * size X := by
  rw [duo, ← Cap.width_pair]
  refine charge_copy hv _ (by simp) _ ?_
  simp [corner, or_imp]

abbrev Loom (X : Type) := (Tap X × Tap X) × (Pair X × Pair X)

def fabric : Loom X → ℂ :=
  tmul (tmul (trio X) (trio X)) (tmul (duo X) (duo X))

def loom (p : Plane) (d r : ℝ) : Layout Plane (Loom X) :=
  ((tri X (wall (-d)) (p + wall (-d)) (wall d)).prod
    (tri X (wall d) (p + wall d) (wall (-d)))).prod
    ((corner X (wall (-d)) (wall (-r))).prod (corner X (wall d) (wall r)))

variable {X}

def spoolRow (i : Tap X) (k : Pair X) : Row X := ((i.1,k.2),(i.2.1,k.2))

def tie (i j k : X) : ℂ := if k = c.xor i j then 1 else 0

omit [Fintype X] [Nonempty X] in
lemma tie_congr {i j k i' j' k' : X} (hi : i = i') (hj : j = j') (hk : k = k') :
    tie c i j k = tie c i' j' k' := by rw [hi,hj,hk]

omit [Nonempty X] in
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

private lemma self_ne {Z : Type} {t : Z → ℂ} (h : t ≠ 0) : tmul t t ≠ 0 := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp h
  exact Function.ne_iff.mpr ⟨(z,z), mul_ne_zero hz hz⟩

private lemma far (p : Plane) (d e : ℝ) :
    dist (p + wall d) (wall e) = dist p (wall (e-d)) := by
  rw [← dist_add_right p (wall (e-d)) (wall d), add_wall, sub_add_cancel]

variable {R d h : ℝ}

lemma base_charge (hv : v.Tight) (side : Side) (hh : 0 ≤ h) (hd : 0 ≤ d) (hR : 0 ≤ R) :
    charge v (base X (side.hub h) d (R+d)) (table c) ≤
      (h + 2*d + Real.sqrt ((2*d)^2 + h^2) + 2*R) * size X := by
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

lemma center_net_approx (hv : v.Tight) (hc : Score.Conic v)
    (side : Side) (hh : 0 ≤ h) (hR : 0 ≤ R) (hd : 0 ≤ d) :
    -(Real.sqrt ((2*d)^2 + h^2) - 2*d) * size X ≤ net v side (solo c R 0 0) h := by
  have m := (price_mix c hc (side.hub h) R d).trans
    (add_le_add (input_charge c v _ _) (base_charge c hv side hh hd hR))
  rw [target_charge c hv _ (by positivity), ← side.hub_zero,
    side.dist_hub, zero_sub, abs_neg, abs_of_nonneg hh] at m
  change _ ≤ charge v ((ground X R 0 0).scene (side.hub h) X) (ThermalPrice.vec (face c)) -
      h * size X + pay X R 0 0
  unfold pay
  linear_combination m

open Filter

lemma center_net (hv : v.Tight) (hc : Score.Conic v)
    (side : Side) (hh : 0 ≤ h) (hR : 0 ≤ R) : 0 ≤ net v side (solo c R 0 0) h := by
  have e : Tendsto (fun d : ℝ => 2*d) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have m := ((Side.tends_sq h).comp e).neg.mul_const (size X)
  simpa using le_of_tendsto m
    ((eventually_ge_atTop _).mono (fun _ hd => center_net_approx c hv hc side hh hR hd))

lemma center (hv : v.Tight) (hc : Score.Conic v) (side : Side) (hR : 0 ≤ R) :
    0 ≤ income v side (solo c R 0 0) :=
  ge_of_tendsto (tendsto_net hv _ _)
    ((eventually_ge_atTop _).mono (fun _ hh => center_net c hv hc side hh hR))

end Pole

variable [Fintype X] [Nonempty X] {v : Profile} {R a b : ℝ}

lemma solo_income (c : Config X) (hv : v.Tight) (hc : Score.Conic v) (side : Side)
    (ha : |a| ≤ R) (hb : |b| ≤ R) :
    income v side (solo c R a b) = 0 :=
  solo_income_of_center c hv hc side (Pole.center c hv hc side ((abs_nonneg _).trans ha)) ha hb

lemma solo_covers (c : Config X) (hv : v.Tight) (hc : Score.Conic v)
    (ha : |a| ≤ R) (hb : |b| ≤ R) :
    Tile.Covers v R (solo c R a b) (Tile.signed c a b) :=
  (solo_supply c hv ha hb).covers hv (fun side => solo_income c hv hc side ha hb)
    (solo_uniform c R a b) (solo_small c ha hb)
