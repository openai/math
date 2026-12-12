module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.CellTower
public import OAI.NumberTheory.Transcendence.Groups.Tangent.Subgroup

/-!
# Big cell for a group with Lie grading

The parameters are independent lower and upper translations, and a diagonal residual
factor (we put it last for convenience). Later, the parameters are read very precisely
from jets in Cayley coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Cell

attribute [local instance 100] LieRing.ofAssociativeRing
open Groups Exponential.Siegel Matrix Flags Set

variable {g : ℕ}

variable {G : Subgroup (GLFlag g)}

abbrev Big (g : ℕ) := Matrix (Idx g) (Idx g) ℂ

def signGL : GLFlag g :=
  ⟨fromBlocks (-1) 0 0 1, fromBlocks (-1) 0 0 1,
    by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩

structure Graded (G : Subgroup (GLFlag g)) : Prop where
  closed : ZClosed (G : Set (GLFlag g))
  connected : ZConnected (G : Set (GLFlag g))
  grade : signGL.val ∈ lieOf G

def lo : Mat g →ₗ[ℂ] Big g where
  toFun x := fromBlocks 0 0 x 0
  map_add' := by simp [fromBlocks_add]
  map_smul' := by simp [fromBlocks_smul]

theorem lo_apply (x : Mat g) : lo x = fromBlocks 0 0 x 0 := rfl

theorem lo_sq (x : Mat g) : lo x ^ 2 = 0 := by
  simp [lo_apply, pow_two, fromBlocks_multiply]

def lower (x : Mat g) : GLFlag g := nilExp (lo x)

theorem lower_val (x : Mat g) : (lower x).val = fromBlocks 1 0 x 1 := by
  rw [lower, nilExp_val ⟨_, lo_sq x⟩, IsNilpotent.exp_eq_sum (lo_sq x)]
  simp [Finset.sum_range_succ, lo_apply]
  rw [← fromBlocks_one, fromBlocks_add]
  simp

theorem regular_lower : Regular (lower (g := g)) :=
  (vRegular_matrix.mp (regular_id.vMatrix.map lo)).toNilExp (fun x => ⟨_, lo_sq x⟩)

def P (G : Subgroup (GLFlag g)) : Submodule ℂ (Mat g) :=
  (lieOf G).toSubmodule.comap lo

theorem Graded.lower_mem [TangentTheory] (h : Graded G) {x : Mat g} :
    lower x ∈ G ↔ x ∈ P G :=
  h.closed.lieAPI.nilExp_mem_iff ⟨_, lo_sq x⟩

def hi : Mat g →ₗ[ℂ] Big g where
  toFun x := fromBlocks 0 x 0 0
  map_add' := by simp [fromBlocks_add]
  map_smul' := by simp [fromBlocks_smul]

theorem hi_apply (x : Mat g) : hi x = fromBlocks 0 x 0 0 := rfl

theorem hi_sq (x : Mat g) : hi x ^ 2 = 0 := by
  simp [hi_apply, pow_two, fromBlocks_multiply]

def upper (x : Mat g) : GLFlag g := nilExp (hi x)

theorem upper_val (x : Mat g) : (upper x).val = fromBlocks 1 x 0 1 := by
  rw [upper, nilExp_val ⟨_, hi_sq x⟩, IsNilpotent.exp_eq_sum (hi_sq x)]
  simp [Finset.sum_range_succ, hi_apply]
  rw [← fromBlocks_one, fromBlocks_add]
  simp

theorem regular_upper : Regular (upper (g := g)) :=
  (vRegular_matrix.mp (regular_id.vMatrix.map hi)).toNilExp (fun x => ⟨_, hi_sq x⟩)

def Q (G : Subgroup (GLFlag g)) : Submodule ℂ (Mat g) :=
  (lieOf G).toSubmodule.comap hi

theorem Graded.upper_mem [TangentTheory] (h : Graded G) {x : Mat g} :
    upper x ∈ G ↔ x ∈ Q G :=
  h.closed.lieAPI.nilExp_mem_iff ⟨_, hi_sq x⟩

theorem upper_sub (x y : Mat g) : upper (y - x) = (upper x)⁻¹ * upper y := by
  rw [eq_inv_mul_iff_mul_eq]
  apply Units.ext
  simp [upper_val, fromBlocks_multiply]

def L (G : Subgroup (GLFlag g)) : Subgroup (GLFlag g) :=
  zIdentityComponent (G ⊓ Subgroup.centralizer {signGL})

theorem L_le (G : Subgroup (GLFlag g)) : L G ≤ G :=
  (zIdentityComponent_le _).trans inf_le_left

theorem Graded.closed_L (h : Graded G) : ZClosed (L G : Set (GLFlag g)) :=
  ZClosed.zIdentityComponent (h.closed.inter (zClosed_centralizer _))

theorem connected_L (G : Subgroup (GLFlag g)) : ZConnected (L G : Set (GLFlag g)) :=
  zConnected_zIdentityComponent _

theorem blocks (m : Big g) : ∃ a b c d : Mat g, m = fromBlocks a b c d :=
  ⟨_, _, _, _, (fromBlocks_toBlocks m).symm⟩

theorem diag_blocks {l : GLFlag g} (hl : l ∈ L G) :
    ∃ a d : Mat g, l.val = fromBlocks a 0 0 d := by
  have e : signGL * l = l * signGL := (zIdentityComponent_le _ hl).2 _ rfl
  obtain ⟨a, b, c, d, r⟩ := blocks l.val
  have he := congrArg Units.val e
  simp [signGL, r, fromBlocks_multiply, fromBlocks_inj] at he
  have hz {x : Mat g} (h : x = -x) : x = 0 := by
    have hm : (2:ℂ) • x = 0 := by rw [two_smul, add_eq_zero_iff_eq_neg]; exact h
    simpa using hm
  exact ⟨_, _, r.trans (fromBlocks_inj.mpr ⟨rfl, hz he.1.symm, hz he.2, rfl⟩)⟩

theorem Graded.split [TangentTheory] (h : Graded G)
    {a b c d : Mat g} (hm : fromBlocks a b c d ∈ lieOf G) :
    c ∈ P G ∧ b ∈ Q G ∧ fromBlocks a 0 0 d ∈ lieOf (L G) := by
  have br {a b c d : Mat g} (hm : fromBlocks a b c d ∈ lieOf G) :
      fromBlocks (0 : Mat g) (-b) c (0 : Mat g) ∈ lieOf G := by
    have := (lieOf G).smul_mem ((2:ℂ)⁻¹) ((lieOf G).lie_mem h.grade hm)
    simp [signGL, LieRing.of_associative_ring_bracket, fromBlocks_multiply,
      sub_eq_add_neg, fromBlocks_add, fromBlocks_neg, fromBlocks_smul, ← two_smul ℂ] at this
    simpa using this
  have hm' : fromBlocks (0 : Mat g) b c (0 : Mat g) ∈ lieOf G := by
    simpa using br (br hm)
  have hc : lo c ∈ lieOf G := by
    simpa [lo_apply, fromBlocks_add, fromBlocks_smul, ← two_smul ℂ] using
      (lieOf G).smul_mem ((2:ℂ)⁻¹) (add_mem hm' (br hm))
  have hb : hi b ∈ lieOf G := by
    simpa [lo_apply, hi_apply, fromBlocks_add, fromBlocks_neg] using add_mem hm' (neg_mem hc)
  refine ⟨hc, hb, ?_⟩
  rw [L, lieOf_component, h.closed.lieAPI.lieOf_inf (zClosed_centralizer _),
    LieSubalgebra.mem_inf, mem_lieOf_centralizer]
  refine ⟨?_, ?_⟩
  · simpa [fromBlocks_add, fromBlocks_neg] using add_mem hm (neg_mem hm')
  · rintro _ rfl
    change fromBlocks (-1) 0 0 1 * _ * fromBlocks (-1) 0 0 1 = _
    simp [fromBlocks_multiply]

abbrev Param (G : Subgroup (GLFlag g)) := P G × L G × Q G

theorem dim_param (h : Graded G) :
    dimAll (Param G) = dimAll (P G) + (dimAll (L G) + dimAll (Q G)) := by
  have := h.closed_L.affine_subgroup
  have := affine_module (P G)
  have := affine_module (Q G)
  simp only [dimAll, Param, zdim_univ_prod]

theorem Graded.affine (h : Graded G) : Affine (Param G) :=
  letI := h.closed_L.affine_subgroup
  letI := affine_module (P G)
  letI := affine_module (Q G)
  inferInstance

theorem Graded.dim_le [TangentTheory] (h : Graded G) :
    zdim (G : Set (GLFlag g)) ≤ dimAll (Param G) := by
  let f : (P G × lieOf (L G) × Q G) →ₗ[ℂ] lieOf G :=
    { toFun := fun v =>
        ⟨lo v.1.val + v.2.1.val + hi v.2.2.val, add_mem (add_mem v.1.prop
          (lieOf_mono (L_le G) v.2.1.prop)) v.2.2.prop⟩
      map_add' := by intros; apply Subtype.ext; simp; abel
      map_smul' := by intros; apply Subtype.ext; simp [smul_add] }
  rw [dim_param h, dim_module, dim_module, dim_group h.closed_L,
    ← h.closed.lieAPI.finrank_lieOf, ← Module.finrank_prod, ← Module.finrank_prod]
  apply LinearMap.finrank_le_finrank_of_surjective (f := f)
  rintro ⟨x, hx⟩
  obtain ⟨a, b, c, d, rfl⟩ := blocks x
  obtain ⟨hc, hb, hl⟩ := h.split hx
  refine ⟨(⟨c, hc⟩, ⟨_, hl⟩, ⟨b, hb⟩), Subtype.ext ?_⟩
  change lo c + fromBlocks a 0 0 d + hi b = _
  simp [lo_apply, hi_apply, fromBlocks_add]

section
variable {R : Type} [CommRing R] [Algebra ℂ R]

def extendM : Mat g →+* Flag g R := (algebraMap ℂ R).mapMatrix

theorem moves_fix {l : GLFlag g} {a b c d : Mat g} (hl : l.val = fromBlocks a b c d)
    (z : Flag g R) :
    Moves l z z ↔
      extendM c - extendM d * z = -(z * (extendM a - extendM b * z)) := by
  rw [Moves, act_graph, bottom, Flags.top, Flags.image, hl, fromBlocks_map,
    Flags.graph, fromBlocks_mul_fromRows]
  simp only [Matrix.mul_one, Matrix.mul_neg, sub_eq_add_neg]
  rfl

theorem upper_fix (y : Mat g) (z : Flag g R) :
    Moves (upper y) z z ↔ z * extendM y * z = 0 := by
  simp [moves_fix (upper_val y), Matrix.mul_sub, Matrix.mul_assoc]
  simp [sub_eq_add_neg]

theorem diag_fix {l : GLFlag g} {a d : Mat g} (hl : l.val = fromBlocks a 0 0 d)
    (z : Flag g R) :
    Moves l z z ↔ extendM d * z = z * extendM a := by
  simp [moves_fix hl]

end

theorem lower_moves (x : Mat g) : Moves (lower x) 0 (-x) := by
  apply act_of_image_eq (w := 1)
  simp [Flags.image, Flags.graph, lower_val, fromBlocks_mul_fromRows]

theorem upper_in_L {x : Mat g} (h : upper x ∈ L G) : x = 0 := by
  obtain ⟨_, _, e⟩ := diag_blocks h
  rw [upper_val, fromBlocks_inj] at e
  exact e.2.1

theorem upper_zero : upper (0 : Mat g) = 1 := Units.ext (by simp [upper_val])

theorem Graded.conj_upper [TangentTheory] (h : Graded G)
    {l} (hl : l ∈ L G) {y} (hy : y ∈ Q G) :
    ∃ z ∈ Q G, l⁻¹ * upper y * l = upper z ∧ (z = 0 ↔ y = 0) := by
  obtain ⟨a, d, e⟩ := diag_blocks hl
  obtain ⟨a', d', e'⟩ := diag_blocks ((L G).inv_mem hl)
  let z := a' * y * d
  have hinv : a' * a = 1 ∧ d' * d = 1 := by
    have := l.inv_val
    change (l⁻¹).val * l.val = 1 at this
    rw [← fromBlocks_one] at this
    simpa only [e, e', fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      fromBlocks_inj, and_self, true_and] using this
  have he : l⁻¹ * upper y * l = upper z := by
    apply Units.ext
    simp [e, e', upper_val, fromBlocks_multiply, hinv, z]
  refine ⟨z, h.upper_mem.mp ?_, he, fun hz => ?_, fun hy => by simp [z, hy]⟩
  · rw [← he]
    have hl' := L_le _ hl
    exact mul_mem (mul_mem (inv_mem hl') (h.upper_mem.mpr hy)) hl'
  · rw [hz, upper_zero, mul_assoc, inv_mul_eq_one] at he
    exact upper_in_L (G := G)
      ((show upper y = 1 from (mul_eq_right.mp he.symm)) ▸ (L G).one_mem)

def bigCell (p : Param G) : GLFlag g :=
  lower p.1.val * (upper p.2.2.val * p.2.1.val)

theorem regular_bigCell : Regular (bigCell (G := G)) :=
  (regular_lower.comp' regular_fst.subtype_val).mul
    ((regular_upper.comp' regular_snd.snd.subtype_val).mul regular_snd.fst.subtype_val)

theorem Graded.mem [TangentTheory] (h : Graded G) (p : Param G) : bigCell p ∈ G :=
  mul_mem (h.lower_mem.mpr p.1.prop) (mul_mem (h.upper_mem.mpr p.2.2.prop) (L_le _ p.2.1.prop))

theorem bigCell_moves (p : Param G) : Moves (bigCell p) 0 (-p.1.val) := by
  obtain ⟨_, _, e⟩ := diag_blocks p.2.1.prop
  exact (lower_moves _).mul (((upper_fix ..).mpr (by simp)).mul
    ((diag_fix e _).mpr (by simp)))

theorem bigCell_fix (p q : Param G) :
    Moves ((bigCell p)⁻¹ * bigCell q) (0 : Mat g) 0 ↔ p.1 = q.1 := by
  rw [← (bigCell_moves p).eq_iff (bigCell_moves q), neg_inj, Subtype.val_inj]

theorem bigCell_ratio {p q : Param G} (h : p.1 = q.1) :
    (bigCell p)⁻¹ * bigCell q =
      p.2.1.val⁻¹ * upper (q.2.2.val - p.2.2.val) * q.2.1.val := by
  simp [bigCell, h, upper_sub, mul_assoc]

theorem injective_bigCell : Function.Injective (bigCell (G := G)) := by
  intro p q h
  have he := inv_mul_eq_one.mpr h
  have hx := (bigCell_fix p q).mp (he ▸ Moves.one _)
  rw [bigCell_ratio hx, mul_assoc, inv_mul_eq_one] at he
  have hy : q.2.2.val - p.2.2.val = 0 :=
    upper_in_L (G := G) (by
      rw [eq_mul_inv_iff_mul_eq.mpr he.symm]
      exact mul_mem p.2.1.prop (inv_mem q.2.1.prop))
  rw [hy, upper_zero, one_mul] at he
  exact Prod.ext hx (Prod.ext (Subtype.ext he) (Subtype.ext (sub_eq_zero.mp hy).symm))

theorem irr_param (G : Subgroup (GLFlag g)) :
    ZIrreducible (univ : Set (Param G)) := by
  simpa only [Param, univ_prod_univ] using (rat_module (P G)).piece.irr.prod
    ((zIrreducible_univ_subtype_iff.mpr (connected_L G).zIrreducible_subgroup).prod
      (rat_module (Q G)).piece.irr)

variable [TangentTheory]

theorem Graded.cell (h : Graded G) : CellMap G (bigCell (G := G)) := by
  have := h.affine
  refine ⟨irr_param _, h.closed, regular_bigCell, h.mem,
    h.connected.zIrreducible_subgroup.subset_zClosure_of_zdim_le
      (range_subset_iff.mpr h.mem) (range_nonempty _) ?_⟩
  rw [← image_univ,
    regular_bigCell.zdim_image_of_injOn zConstructible_univ injective_bigCell.injOn]
  exact h.dim_le

theorem Graded.dim (h : Graded G) : zdim (G : Set (GLFlag g)) = dimAll (Param G) := by
  have := h.affine
  refine h.dim_le.antisymm ?_
  rw [dimAll, ← regular_bigCell.zdim_image_of_injOn zConstructible_univ injective_bigCell.injOn]
  exact zdim_mono (image_subset_iff.mpr fun _ _ => h.mem _)

theorem Graded.plane (h : Graded G) :
    orbit 1 G 0 = (P G : Set (Mat g)) := by
  ext z
  rw [mem_orbit_one]
  constructor
  · rintro ⟨m, hm, ha, rfl⟩
    rw [← (closed_module (P G)).zClosure_eq]
    apply act_mem_zClosure regular_id regular_const _ (h.cell.dense hm) ha
    rintro _ ⟨p, rfl⟩ _
    rw [id_eq, (bigCell_moves p).2]
    exact (P G).neg_mem p.1.prop
  · intro hz
    exact ⟨_, h.lower_mem.mpr (neg_mem (show z ∈ P G from hz)),
      by simpa only [Moves, neg_neg] using lower_moves (-z)⟩

/-! ## Star-stable graded groups -/

structure StarGraded (G : Subgroup (GLFlag g)) : Prop extends Graded G where
  star_mem : ∀ {x}, x ∈ G → star x ∈ G

namespace StarGraded

variable (h : StarGraded G)
include h

theorem adj {y} (hy : y ∈ Q G) : yᴴ ∈ P G := by
  rw [← h.lower_mem]
  have e : lower yᴴ = star (upper y) := Units.ext (by
    simp [lower_val, upper_val, star_eq_conjTranspose, fromBlocks_conjTranspose])
  exact e ▸ h.star_mem (h.upper_mem.mpr hy)

theorem adj' {x} (hx : x ∈ P G) : xᴴ ∈ Q G := by
  rw [← h.upper_mem]
  have e : upper xᴴ = star (lower x) := Units.ext (by
    simp [lower_val, upper_val, star_eq_conjTranspose, fromBlocks_conjTranspose])
  exact e ▸ h.star_mem (h.lower_mem.mpr hx)

theorem same : dimAll (Q G) = dimAll (P G) := by
  let e : Q G ≃ₗ[ℝ] P G :=
    { toFun := fun y => ⟨_, h.adj y.prop⟩
      invFun := fun x => ⟨_, h.adj' x.prop⟩
      left_inv := fun _ => Subtype.ext (conjTranspose_conjTranspose _)
      right_inv := fun _ => Subtype.ext (conjTranspose_conjTranspose _)
      map_add' := fun _ _ => Subtype.ext (conjTranspose_add ..)
      map_smul' := fun _ _ => Subtype.ext (by simp) }
  rw [dim_module, dim_module]
  have he := e.finrank_eq
  rw [← Module.finrank_mul_finrank ℝ ℂ, ← Module.finrank_mul_finrank ℝ ℂ (P G)] at he
  simpa using he

open scoped ComplexOrder

theorem detect {y} (hy : y ∈ Q G) (hz : ∀ x ∈ P G, x * y * x = 0) : y = 0 := by
  rw [← conjTranspose_mul_self_eq_zero, ← conjTranspose_mul_self_eq_zero, conjTranspose_mul,
    conjTranspose_conjTranspose, ← Matrix.mul_assoc, hz _ (h.adj hy), Matrix.zero_mul]

omit h [TangentTheory] in
theorem graph_zero_adj (J : Matrix (Idx g) (Fin g) ℂ) :
    (Flags.graph 0)ᴴ * J = J.submatrix Sum.inl id := by
  ext i j
  simp [Matrix.mul_apply, Flags.graph, Fintype.sum_sum_type, Matrix.one_apply]

omit h [TangentTheory] in
theorem gram (a : GLFlag g) (z : Mat g) :
    IsUnit ((a.val * Flags.graph z)ᴴ * (a.val * Flags.graph z)) := by
  refine (PosDef.conjTranspose_mul_self _ (Function.LeftInverse.injective
    (g := ((Flags.graph 0)ᴴ * (a⁻¹).val).mulVec) ?_)).isUnit
  intro v
  rw [mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc (a⁻¹).val]
  simp [graph_zero_adj]
  exact one_mulVec _

omit [TangentTheory] in
/-- A closure point falls in a translate of the big chart. -/
theorem chart {a : GLFlag g} {z : Mat g} (hz : z ∈ zClosure (orbit a G 0)) :
    ∃ m ∈ G, Admissible (m * a⁻¹) z := by
  let v := (a⁻¹).val * Flags.graph z
  let u := {w : Mat g | (vᴴ * ((a⁻¹).val * Flags.graph w)).det ≠ 0}
  have hr : Regular (Flags.graph (g := g) (R := ℂ)) :=
    regular_matrix fun i j => by
      cases i
      · exact regular_const
      · exact (regular_id.matrix_apply _ _).neg
  have hu : ZOpen u := ((regular_const.matrix_mul
    (regular_const.matrix_mul hr)).matrix_det.zClosed_eq regular_const).isOpen_compl
  have hz' : z ∈ u := (isUnit_iff_isUnit_det _ |>.mp (gram a⁻¹ z)).ne_zero
  obtain ⟨w, hw, m, hm, ha, rfl⟩ := zClosure_nonempty.mp
    ⟨z, hu.inter_zClosure ⟨hz', hz⟩⟩
  refine ⟨star m, h.star_mem hm, ?_⟩
  have hq : IsUnit (vᴴ * (m.val * Flags.graph 0)) := by
    have hi := ha.image_eq
    simp [Flags.image] at hi
    rw [← show (a⁻¹).val * (a.val * m.val * Flags.graph (0 : Mat g)) = m.val * Flags.graph (0 : Mat g)
      by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul], hi, ← Matrix.mul_assoc (a⁻¹).val, ← Matrix.mul_assoc]
    exact ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hw)).mul ha
  have := hq.star
  rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul,
    Matrix.mul_assoc, graph_zero_adj] at this
  simpa [v, Admissible, Flags.top, Flags.image, star_eq_conjTranspose, Matrix.mul_assoc] using this

theorem closed_orbit (a : GLFlag g) : ZClosed (orbit a G (0 : Mat g)) := by
  suffices e : zClosure (orbit a G (0 : Mat g)) ⊆ orbit a G 0 from
    (e.antisymm subset_zClosure) ▸ zClosed_zClosure
  intro z hz
  obtain ⟨m, hm, ha⟩ := h.chart hz
  have hy : act (m*a⁻¹) z ∈ orbit 1 G 0 := by
    have hc : ZClosed (orbit 1 G (0 : Mat g)) := by rw [h.plane]; exact closed_module _
    rw [← hc.zClosure_eq]
    apply act_mem_zClosure regular_const regular_id _ hz ha
    rintro w ⟨n, hn, hb, rfl⟩ hw
    rw [mem_orbit_one]
    exact ⟨_, G.mul_mem hm hn, by simpa [mul_assoc] using act_comp hb hw⟩
  obtain ⟨n, hn, hb⟩ := mem_orbit_one.mp hy
  exact ⟨_, G.mul_mem (G.inv_mem hm) hn, by
    simpa [Moves, mul_assoc] using
      (show Moves (m*a⁻¹) z _ from ⟨ha, rfl⟩).inv.mul (show Moves n 0 _ from hb)⟩

end StarGraded
end OAI.NumberTheory.Transcendence.MixedTate.Jets.Cell
