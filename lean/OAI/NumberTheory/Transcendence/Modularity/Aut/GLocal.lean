module

public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import OAI.NumberTheory.Transcendence.MumfordTate.J.DepthBasic
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# The local group GL₂

* `G2` elementary matrices over commutative rings and some identities.
  Use `apply Units.ext; simp` for further identities; add
  `-map_inv`, `-AddChar.map_neg_eq_inv` as necessary.
  Notation: `n` upper, `l` lower, `a` and `d` modify a single diagonal entry,
  `z` is scalar, `w` Weyl (rotation by π/2).
* `GLq q`, precisely Mathlib `GL (Fin 2) ℚ_[q]`, the group of 2×2
  invertible matrices over ℚq with the usual topology.
  We abbreviate elementary matrices e.g. `GLq.n q = G2.n ℚ_[q]`;
  thus `G2` lemmas work on these too.
* `GLq.K`, `Kp,K1,K0` (argument `m` indexes q^m),
  `I` upper Iwahori, `W` normalizing coset.
  Topology, reduction, membership. `r` abbreviation for 1/q.
  Use `simp [-Padic.norm_p,norm_q]` to keep this form.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Modularity

noncomputable section

open Matrix Matrix.GeneralLinearGroup
open Filter Topology

namespace G2

variable (R : Type*) [CommRing R]

def n : AddChar R (GL (Fin 2) R) := upperRightHom

def l : AddChar R (GL (Fin 2) R) where
  toFun x := ⟨!![1,0; x,1], !![1,0; -x,1], by simp [one_fin_two], by simp [one_fin_two]⟩
  map_zero_eq_one' := by simp [Units.ext_iff, one_fin_two]
  map_add_eq_mul' _ _ := by simp [Units.ext_iff]

def a : Rˣ →* GL (Fin 2) R where
  toFun x := ⟨!![x,0; 0,1], !![↑x⁻¹,0; 0,1], by simp [one_fin_two], by simp [one_fin_two]⟩
  map_one' := by simp [Units.ext_iff, one_fin_two]
  map_mul' _ _ := by simp [Units.ext_iff]

def d : Rˣ →* GL (Fin 2) R where
  toFun x := ⟨!![1,0; 0,x], !![1,0; 0,↑x⁻¹], by simp [one_fin_two], by simp [one_fin_two]⟩
  map_one' := by simp [Units.ext_iff, one_fin_two]
  map_mul' _ _ := by simp [Units.ext_iff]

def z : Rˣ →* GL (Fin 2) R :=
  GeneralLinearGroup.scalar _

def w : GL (Fin 2) R :=
  ⟨!![0,-1; 1,0], !![0,1; -1,0], by simp [one_fin_two], by simp [one_fin_two]⟩

@[simp] lemma val_n (x : R) : (n R x).val = !![1,x; 0,1] := by rfl

@[simp] lemma det_n (x : R) : (n R x).det = 1 := by
  ext; rw [val_det_apply]; simp

@[simp] lemma val_l (x : R) : (l R x).val = !![1,0; x,1] := by rfl

@[simp] lemma det_l (x : R) : (l R x).det = 1 := by
  ext; rw [val_det_apply]; simp

@[simp] lemma val_a (x : Rˣ) : (a R x).val = !![↑x,0; 0,1] := by rfl

@[simp] lemma det_a (x : Rˣ) : (a R x).det = x := by
  ext; rw [val_det_apply]; simp

@[simp] lemma val_d (x : Rˣ) : (d R x).val = !![1,0; 0,↑x] := by rfl

@[simp] lemma det_d (x : Rˣ) : (d R x).det = x := by
  ext; rw [val_det_apply]; simp

@[simp] lemma val_z (x : Rˣ) : (z R x).val = !![↑x,0; 0,↑x] := by
  change Matrix.scalar _ _ = _
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] lemma det_z (x : Rˣ) : (z R x).det = x ^ 2 := by
  ext; rw [val_det_apply]; simp [sq]

@[simp] lemma val_w : (w R).val = !![0,-1; 1,0] := by rfl

@[simp] lemma det_w : (w R).det = 1 := by
  ext; rw [val_det_apply]; simp

variable {R} {S : Type*} [CommRing S] (f : R →+* S)

@[simp] lemma map_n (x : R) :
    GeneralLinearGroup.map f (n R x) = n S (f x) := by
  ext i j; rw [GeneralLinearGroup.map_apply]
  fin_cases i <;> fin_cases j <;> simp

@[simp] lemma map_l (x : R) :
    GeneralLinearGroup.map f (l R x) = l S (f x) := by
  ext i j; rw [GeneralLinearGroup.map_apply]
  fin_cases i <;> fin_cases j <;> simp

@[simp] lemma map_a (x : Rˣ) :
    GeneralLinearGroup.map f (a R x) = a S (Units.map f.toMonoidHom x) := by
  ext i j; rw [GeneralLinearGroup.map_apply]
  fin_cases i <;> fin_cases j <;> simp

@[simp] lemma map_d (x : Rˣ) :
    GeneralLinearGroup.map f (d R x) = d S (Units.map f.toMonoidHom x) := by
  ext i j; rw [GeneralLinearGroup.map_apply]
  fin_cases i <;> fin_cases j <;> simp

@[simp] lemma map_z (x : Rˣ) :
    GeneralLinearGroup.map f (z R x) = z S (Units.map f.toMonoidHom x) := by
  ext i j; rw [GeneralLinearGroup.map_apply]
  fin_cases i <;> fin_cases j <;> simp

@[simp] lemma map_w :
    GeneralLinearGroup.map f (w R) = w S := by
  ext i j; rw [GeneralLinearGroup.map_apply]
  fin_cases i <;> fin_cases j <;> simp

section
variable (R) [TopologicalSpace R] [IsTopologicalRing R]

@[fun_prop] lemma continuous_n : Continuous (n R) := continuous_upperRightHom

@[fun_prop] lemma continuous_l : Continuous (l R) := by
  rw [Units.continuous_iff]
  simp only [← AddChar.map_neg_eq_inv, val_l]
  constructor <;> refine continuous_matrix fun i j => ?_ <;>
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop

omit [IsTopologicalRing R]
@[fun_prop] lemma continuous_a : Continuous (a R) := by
  rw [Units.continuous_iff]
  simp only [← map_inv, val_a]
  constructor <;> refine continuous_matrix fun i j => ?_ <;>
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop

@[fun_prop] lemma continuous_d : Continuous (d R) := by
  rw [Units.continuous_iff]
  simp only [← map_inv, val_d]
  constructor <;> refine continuous_matrix fun i j => ?_ <;>
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop

@[fun_prop] lemma continuous_z : Continuous (z R) := by
  rw [Units.continuous_iff]
  simp only [← map_inv, val_z]
  constructor <;> refine continuous_matrix fun i j => ?_ <;>
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
end

variable (R)

/-- Upper Borel. -/
def B : Subgroup (GL (Fin 2) R) where
  carrier := {g | g 1 0 = 0}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change x 1 0 = 0 at hx
    change y 1 0 = 0 at hy
    simp [mul_apply, Fin.sum_univ_two, hx, hy]
  inv_mem' {x} hx := by
    change x 1 0 = 0 at hx
    simp [coe_units_inv, Matrix.inv_def, adjugate_fin_two, hx]

theorem mem_B (g : GL (Fin 2) R) : g ∈ B R ↔ g 1 0 = 0 := Iff.rfl

/-- Borel top-left. -/
def tl : B R →* Rˣ := MonoidHom.toHomUnits {
  toFun := fun g => g.val 0 0
  map_one' := by simp
  map_mul' x y := by simp [mul_apply, Fin.sum_univ_two, (mem_B _ _).mp y.property] }

/-- Borel bottom-right. -/
def br : B R →* Rˣ := MonoidHom.toHomUnits {
  toFun := fun g => g.val 1 1
  map_one' := by simp
  map_mul' x y := by simp [mul_apply, Fin.sum_univ_two, (mem_B _ _).mp x.property] }

@[simp] lemma val_tl (g : B R) : ↑(tl R g) = g.val 0 0 := by rfl
@[simp] lemma val_br (g : B R) : ↑(br R g) = g.val 1 1 := by rfl

def B1 : Subgroup (GL (Fin 2) R) := (br R).ker.map (B R).subtype

theorem mem_B1 (g : GL (Fin 2) R) :
    g ∈ B1 R ↔ g 1 0 = 0 ∧ g 1 1 = 1 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.property, congrArg Units.val ((br R).mem_ker.mp hx)⟩
  · rintro ⟨h1,h2⟩
    exact ⟨⟨g,h1⟩,(br R).mem_ker.mpr (Units.ext h2),rfl⟩

end G2

abbrev GLq (q : Nat.Primes) := GL (Fin 2) ℚ_[q]

namespace GLq

variable (q : Nat.Primes)

/-- Uniformizer at q. -/
def πq : ℚ_[q]ˣ := Units.mk0 q.val (Nat.cast_ne_zero.mpr q.prop.ne_zero)
@[simp] lemma val_πq : (πq q).val = q.val := by rfl

abbrev n := G2.n ℚ_[q]
abbrev l := G2.l ℚ_[q]
abbrev a := G2.a ℚ_[q]
abbrev d := G2.d ℚ_[q]
abbrev z := G2.z ℚ_[q]
abbrev w := G2.w ℚ_[q]
abbrev B := G2.B ℚ_[q]
abbrev tl := G2.tl ℚ_[q]
abbrev br := G2.br ℚ_[q]


def W : GLq q := w q * a q (πq q)
@[simp] lemma val_W : (W q).val = !![0,-1; ↑q.val,0] := by simp [W]
@[simp] lemma det_W : (W q).det = πq q := by simp [W]

open scoped Matrix.Norms.Elementwise MatrixUltra

local notation "M" R:arg => Matrix (Fin 2) (Fin 2) R

theorem val_openEmbedding : IsOpenEmbedding (fun x : GLq q => x.val) :=
  letI : CompleteSpace (M ℚ_[q]) := inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → ℚ_[q]))
  Units.isOpenEmbedding_val

instance : TotallyDisconnectedSpace (GLq q) :=
  letI : TotallyDisconnectedSpace (M ℚ_[q]) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 2 → Fin 2 → ℚ_[q]))
  (val_openEmbedding q).isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

instance : TotallyDisconnectedSpace (ℚ_[q]ˣ) :=
  Units.isOpenEmbedding_val.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

instance : LocallyCompactSpace (GLq q) :=
  letI : LocallyCompactSpace (M ℚ_[q]) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℚ_[q]))
  (val_openEmbedding q).locallyCompactSpace

instance : SecondCountableTopology (GLq q) :=
  letI : SecondCountableTopology (M ℚ_[q]) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℚ_[q]))
  (val_openEmbedding q).isInducing.secondCountableTopology

instance : SecondCountableTopology (ℚ_[q]ˣ) :=
  Units.isOpenEmbedding_val.isInducing.secondCountableTopology

abbrev GLZ := GL (Fin 2) ℤ_[q]

instance : CompactSpace (GLZ q) :=
  letI : CompactSpace (M ℤ_[q]) :=
    inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[q]))
  inferInstance

def incl : GLZ q →* GLq q := GeneralLinearGroup.map PadicInt.Coe.ringHom

@[simp] theorem incl_apply (x : GLZ q) (i j) : incl q x i j = x i j := by rfl

def K : Subgroup (GLq q) := (incl q).range

theorem mem_K (g : GLq q) :
    g ∈ K q ↔ (∀ i j, ‖g i j‖ ≤ 1) ∧ ‖(g.det : ℚ_[q])‖ = 1 := by
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨fun i j => (x i j).property, ?_⟩
    rw [incl, GeneralLinearGroup.map_det]
    exact PadicInt.isUnit_iff.mp x.det.isUnit
  · rintro ⟨he,hd⟩
    let A : M ℤ_[q] := .of (fun i j => ⟨g i j,he i j⟩)
    have hdet : IsUnit A.det := by
      apply PadicInt.isUnit_iff.mpr
      change ‖PadicInt.Coe.ringHom A.det‖ = _
      rw [RingHom.map_det]
      exact hd
    exact ⟨mk'' A hdet, Units.ext rfl⟩

theorem incl_embedding : IsEmbedding (incl q) := by
  have : IsEmbedding (PadicInt.Coe.ringHom : ℤ_[q] →+* ℚ_[q]) := .subtypeVal
  exact this.generalLinearGroup_map

theorem isCompact_K : IsCompact (K q : Set (GLq q)) :=
  isCompact_range (incl_embedding q).continuous

instance : CompactSpace (K q) := isCompact_iff_compactSpace.mp (isCompact_K q)

theorem isOpen_K : IsOpen (K q : Set (GLq q)) := by
  have : (K q : Set (GLq q)) =
      (⋂ i, ⋂ j, (fun g : GLq q => g i j) ⁻¹' Metric.closedBall 0 1) ∩
        (fun g => g.det.val) ⁻¹' Metric.sphere 0 1 := by
    ext
    simp [mem_K,Metric.mem_closedBall]
  rw [this]
  exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage (by fun_prop)).inter
    ((IsUltrametricDist.isOpen_sphere _ one_ne_zero).preimage (by fun_prop))

instance : Fact (∀ q, IsOpen (K q : Set (GLq q))) := ⟨isOpen_K⟩

theorem incl_openEmbedding : IsOpenEmbedding (incl q) :=
  ⟨incl_embedding q, isOpen_K q⟩

def integral : K q ≃* GLZ q := (MonoidHom.ofInjective (incl_embedding q).injective).symm

@[simp] theorem coe_integral_symm (x : GLZ q) :
    ((integral q).symm x : GLq q) = incl q x := by rfl

@[simp] theorem incl_integral (g : K q) : incl q (integral q g) = (g : GLq q) :=
  congrArg Subtype.val ((integral q).symm_apply_apply g)

@[simp] theorem coe_integral_apply (g : K q) (i j) :
    (integral q g i j : ℚ_[q]) = g.val i j :=
  congrArg (fun x : GLq q => x i j) (incl_integral q g)

variable (m : ℕ)

/-- Reduction modulo q^m. -/
def red : K q →* GL (Fin 2) (ZMod (q.val ^ m)) :=
  (MumfordTate.J.redPow q m).comp (integral q).toMonoidHom

theorem red_apply (g : K q) (i j) :
    red q m g i j = PadicInt.toZModPow m (integral q g i j) := by rfl

def Kp : Subgroup (GLq q) := (red q m).ker.map (K q).subtype
def K0 : Subgroup (GLq q) := ((G2.B _).comap (red q m)).map (K q).subtype
def K1 : Subgroup (GLq q) := ((G2.B1 _).comap (red q m)).map (K q).subtype

/-- Upper Iwahori. -/
abbrev I := K0 q 1

theorem mem_Kp_red (g : K q) : (g : GLq q) ∈ Kp q m ↔ red q m g = 1 := by
  simp [Kp]

theorem mem_K0_red (g : K q) :
    (g : GLq q) ∈ K0 q m ↔ red q m g 1 0 = 0 := by
  simp [K0,G2.mem_B]

theorem mem_K1_red (g : K q) :
    (g : GLq q) ∈ K1 q m ↔ red q m g 1 0 = 0 ∧ red q m g 1 1 = 1 := by
  simp [K1,G2.mem_B1]

theorem Kp_le (q : Nat.Primes) (m : ℕ) : Kp q m ≤ K q := Subgroup.map_subtype_le _
theorem K0_le : K0 q m ≤ K q := Subgroup.map_subtype_le _
theorem K1_le : K1 q m ≤ K q := Subgroup.map_subtype_le _

theorem Kp_le_K1 : Kp q m ≤ K1 q m := by
  apply Subgroup.map_mono
  intro g hg
  rw [Subgroup.mem_comap, (red q m).mem_ker.mp hg]
  exact one_mem _

theorem K1_le_K0 : K1 q m ≤ K0 q m :=
  Subgroup.map_mono (fun _ h => ((G2.mem_B1 _ _).mp h).1)

theorem Kp_le_K0 : Kp q m ≤ K0 q m := (Kp_le_K1 ..).trans (K1_le_K0 ..)

/-- Base radius 1/q. -/
def r := MumfordTate.J.Depth.r q

theorem r_pos : 0 < r q := MumfordTate.J.Depth.r_pos q
theorem r_lt : r q < 1 := MumfordTate.J.Depth.r_lt q
theorem r_pow_le : r q ^ m ≤ 1 := MumfordTate.J.Depth.pow_le q m

theorem r_def : r q = (q.val : ℝ)⁻¹ := Padic.norm_p
theorem norm_q : ‖(q.val : ℚ_[q])‖ = r q := by rfl

theorem small (x y : ℤ_[q]) :
    ‖(x : ℚ_[q]) - y‖ ≤ r q ^ m ↔ PadicInt.toZModPow m x = PadicInt.toZModPow m y :=
  MumfordTate.J.Depth.small ..

theorem red_entry_eq (g h : K q) (i j) :
    red q m g i j = red q m h i j ↔ ‖g.val i j - h.val i j‖ ≤ r q ^ m := by
  rw [red_apply,red_apply,← small,coe_integral_apply,coe_integral_apply]

theorem red_eq (g h : K q) :
    red q m g = red q m h ↔ ∀ i j, ‖g.val i j - h.val i j‖ ≤ r q ^ m := by
  rw [Units.ext_iff,← Matrix.ext_iff]
  simp only [red_entry_eq]

private lemma mem_aux (H : Subgroup (GLq q)) (hle : H ≤ K q) (P : GLq q → Prop)
    (h : ∀ g : K q, g.val ∈ H ↔ P g.val) (g : GLq q) :
    g ∈ H ↔ g ∈ K q ∧ P g :=
  ⟨fun hg => ⟨hle hg, (h ⟨_,hle hg⟩).mp hg⟩, fun hg => (h ⟨_,hg.1⟩).mpr hg.2⟩

theorem mem_Kp (g : GLq q) :
    g ∈ Kp q m ↔ g ∈ K q ∧ ∀ i j, ‖g i j - (1 : GLq q) i j‖ ≤ r q ^ m := by
  revert g; apply mem_aux _ _ (Kp_le ..)
  intro g
  rw [mem_Kp_red,← map_one (red q m),red_eq]
  rfl

theorem mem_K0 (g : GLq q) :
    g ∈ K0 q m ↔ g ∈ K q ∧ ‖g 1 0‖ ≤ r q ^ m := by
  revert g; apply mem_aux _ _ (K0_le ..)
  intro g
  rw [mem_K0_red]
  simpa using red_entry_eq q m g 1 1 0

theorem mem_K1 (g : GLq q) :
    g ∈ K1 q m ↔ g ∈ K q ∧ ‖g 1 0‖ ≤ r q ^ m ∧ ‖g 1 1 - 1‖ ≤ r q ^ m := by
  revert g; apply mem_aux _ _ (K1_le ..)
  intro g
  rw [mem_K1_red]
  simpa using and_congr (red_entry_eq q m g 1 1 0) (red_entry_eq q m g 1 1 1)

theorem r_antitone : Antitone (fun i : ℕ => r q ^ i) := fun _ _ => MumfordTate.J.Depth.pow_mono q

theorem Kp_anti : Antitone (Kp q) := by
  intro i j h g hg
  rw [mem_Kp] at hg ⊢
  exact ⟨hg.1, fun _ _ => (hg.2 ..).trans (r_antitone q h)⟩

theorem K0_anti : Antitone (K0 q) := by
  intro i j h g hg
  rw [mem_K0] at hg ⊢
  exact ⟨hg.1, hg.2.trans (r_antitone q h)⟩

theorem K1_anti : Antitone (K1 q) := by
  intro i j h g hg
  rw [mem_K1] at hg ⊢
  exact ⟨hg.1, hg.2.1.trans (r_antitone q h), hg.2.2.trans (r_antitone q h)⟩

@[simp] theorem Kp_zero : Kp q 0 = K q := by
  have : Subsingleton (ZMod (q.val ^ 0)) := by rw [pow_zero]; infer_instance
  exact le_antisymm (Kp_le ..) fun g hg =>
    (mem_Kp_red q 0 ⟨g,hg⟩).mpr (Units.ext (Matrix.ext fun _ _ => Subsingleton.elim ..))

@[simp] theorem K0_zero : K0 q 0 = K q :=
  le_antisymm (K0_le ..) ((Kp_zero q).ge.trans (Kp_le_K0 ..))

@[simp] theorem K1_zero : K1 q 0 = K q :=
  le_antisymm (K1_le ..) ((Kp_zero q).ge.trans (Kp_le_K1 ..))

theorem Kp_basis : (𝓝 (1 : GLq q)).HasBasis (fun _ => True) (fun m => ↑(Kp q m)) := by
  have h := (MumfordTate.J.depth_basis q (Fin 2)).map (incl q)
  rw [(incl_openEmbedding q).map_nhds_eq, map_one] at h
  refine h.congr (fun _ => Iff.rfl) fun m _ => ?_
  ext
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨(integral q).symm x, (red q m).mem_ker.mpr ?_, rfl⟩
    rw [red,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.apply_symm_apply]
    exact hx
  · rintro ⟨g,hg,rfl⟩
    exact ⟨integral q g, hg, incl_integral q g⟩

theorem isOpen_Kp : IsOpen (Kp q m : Set (GLq q)) :=
  (Kp q m).isOpen_of_mem_nhds ((Kp_basis q).mem_of_mem trivial)

theorem Kp_subgroupOf : (Kp q m).subgroupOf (K q) = (red q m).ker := by
  ext
  exact mem_Kp_red ..

instance : ((Kp q m).subgroupOf (K q)).Normal := Kp_subgroupOf q m ▸ MonoidHom.normal_ker _

theorem Kp_normal : K q ≤ Subgroup.normalizer (Kp q m : Set (GLq q)) :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer (Kp_le ..)).mp inferInstance

@[simp] theorem n_mem_K (x : ℚ_[q]) :
    n q x ∈ K q ↔ ‖x‖ ≤ 1 := by
  simp [mem_K, Fin.forall_fin_two]

@[simp] theorem n_mem_Kp (x : ℚ_[q]) :
    n q x ∈ Kp q m ↔ ‖x‖ ≤ r q ^ m := by
  simp [mem_Kp, Fin.forall_fin_two, (pow_pos (r_pos q) m).le]
  exact fun h => h.trans (r_pow_le q m)

@[simp] theorem n_mem_K0 (x : ℚ_[q]) :
    n q x ∈ K0 q m ↔ ‖x‖ ≤ 1 := by
  simp [mem_K0, (pow_pos (r_pos q) m).le]

@[simp] theorem n_mem_K1 (x : ℚ_[q]) :
    n q x ∈ K1 q m ↔ ‖x‖ ≤ 1 := by
  simp [mem_K1, (pow_pos (r_pos q) m).le]

@[simp] theorem l_mem_K (x : ℚ_[q]) :
    l q x ∈ K q ↔ ‖x‖ ≤ 1 := by
  simp [mem_K, Fin.forall_fin_two]

@[simp] theorem l_mem_Kp (x : ℚ_[q]) :
    l q x ∈ Kp q m ↔ ‖x‖ ≤ r q ^ m := by
  simp [mem_Kp, Fin.forall_fin_two, (pow_pos (r_pos q) m).le]
  exact fun h => h.trans (r_pow_le q m)

@[simp] theorem l_mem_K0 (x : ℚ_[q]) :
    l q x ∈ K0 q m ↔ ‖x‖ ≤ r q ^ m := by
  simp [mem_K0]
  exact fun h => h.trans (r_pow_le q m)

@[simp] theorem l_mem_K1 (x : ℚ_[q]) :
    l q x ∈ K1 q m ↔ ‖x‖ ≤ r q ^ m := by
  simp [mem_K1, (pow_pos (r_pos q) m).le]
  exact fun h => h.trans (r_pow_le q m)

@[simp] theorem a_mem_K (x : ℚ_[q]ˣ) :
    a q x ∈ K q ↔ ‖(x : ℚ_[q])‖ = 1 := by
  simp [mem_K, Fin.forall_fin_two]
  exact fun h => h.le

@[simp] theorem a_mem_Kp (x : ℚ_[q]ˣ) :
    a q x ∈ Kp q m ↔ ‖(x : ℚ_[q])‖ = 1 ∧ ‖(x : ℚ_[q]) - 1‖ ≤ r q ^ m := by
  simp [mem_Kp, Fin.forall_fin_two, (pow_pos (r_pos q) m).le]

@[simp] theorem a_mem_K0 (x : ℚ_[q]ˣ) :
    a q x ∈ K0 q m ↔ ‖(x : ℚ_[q])‖ = 1 := by
  simp [mem_K0, (pow_pos (r_pos q) m).le]

@[simp] theorem a_mem_K1 (x : ℚ_[q]ˣ) :
    a q x ∈ K1 q m ↔ ‖(x : ℚ_[q])‖ = 1 := by
  simp [mem_K1, (pow_pos (r_pos q) m).le]

@[simp] theorem d_mem_K (x : ℚ_[q]ˣ) :
    d q x ∈ K q ↔ ‖(x : ℚ_[q])‖ = 1 := by
  simp [mem_K, Fin.forall_fin_two]
  exact fun h => h.le

@[simp] theorem d_mem_Kp (x : ℚ_[q]ˣ) :
    d q x ∈ Kp q m ↔ ‖(x : ℚ_[q])‖ = 1 ∧ ‖(x : ℚ_[q]) - 1‖ ≤ r q ^ m := by
  simp [mem_Kp, Fin.forall_fin_two, (pow_pos (r_pos q) m).le]

@[simp] theorem d_mem_K0 (x : ℚ_[q]ˣ) :
    d q x ∈ K0 q m ↔ ‖(x : ℚ_[q])‖ = 1 := by
  simp [mem_K0, (pow_pos (r_pos q) m).le]

@[simp] theorem d_mem_K1 (x : ℚ_[q]ˣ) :
    d q x ∈ K1 q m ↔ ‖(x : ℚ_[q])‖ = 1 ∧ ‖(x : ℚ_[q]) - 1‖ ≤ r q ^ m := by
  simp [mem_K1, (pow_pos (r_pos q) m).le]

@[simp] theorem z_mem_K (x : ℚ_[q]ˣ) :
    z q x ∈ K q ↔ ‖(x : ℚ_[q])‖ = 1 := by
  have h : -1 < ‖(x : ℚ_[q])‖ := lt_of_lt_of_le (neg_lt_zero.mpr zero_lt_one) (norm_nonneg _)
  simp [mem_K, Fin.forall_fin_two, h.ne']
  exact fun h => h.le

@[simp] theorem z_mem_Kp (x : ℚ_[q]ˣ) :
    z q x ∈ Kp q m ↔ ‖(x : ℚ_[q])‖ = 1 ∧ ‖(x : ℚ_[q]) - 1‖ ≤ r q ^ m := by
  simp [mem_Kp, Fin.forall_fin_two, (pow_pos (r_pos q) m).le]

@[simp] theorem z_mem_K0 (x : ℚ_[q]ˣ) :
    z q x ∈ K0 q m ↔ ‖(x : ℚ_[q])‖ = 1 := by
  simp [mem_K0, (pow_pos (r_pos q) m).le]

@[simp] theorem z_mem_K1 (x : ℚ_[q]ˣ) :
    z q x ∈ K1 q m ↔ ‖(x : ℚ_[q])‖ = 1 ∧ ‖(x : ℚ_[q]) - 1‖ ≤ r q ^ m := by
  simp [mem_K1, (pow_pos (r_pos q) m).le]

@[simp] theorem w_mem_K : w q ∈ K q := by
  simp [mem_K,Fin.forall_fin_two]

end GLq

namespace G2

variable {R : Type*} [CommRing R]

theorem w_sq (R : Type*) [CommRing R] : w R ^ 2 = z R (-1) := by
  simp [Units.ext_iff, sq]

theorem a_d (x : Rˣ) : a R x * d R x = z R x := by
  simp [Units.ext_iff]

theorem a_d_comm (x y : Rˣ) : a R x * d R y = d R y * a R x := by
  simp [Units.ext_iff]

theorem z_comm (x : Rˣ) (g : GL (Fin 2) R) : z R x * g = g * z R x := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,eta_fin_two g.val]
  simp [mul_comm]

theorem a_n (x : Rˣ) (y : R) :
    a R x * n R y = n R (↑x * y) * a R x := by
  simp [Units.ext_iff]

theorem d_n (x : Rˣ) (y : R) :
    d R x * n R y = n R (↑x⁻¹ * y) * d R x := by
  simp [Units.ext_iff]
  rw [mul_comm _ y,mul_assoc, Units.inv_mul,mul_one]

theorem a_l (x : Rˣ) (y : R) :
    a R x * l R y = l R (↑x⁻¹ * y) * a R x := by
  simp [Units.ext_iff]
  rw [mul_comm _ y,mul_assoc, Units.inv_mul,mul_one]

theorem d_l (x : Rˣ) (y : R) :
    d R x * l R y = l R (↑x * y) * d R x := by
  simp [Units.ext_iff]
theorem w_a (x : Rˣ) : w R * a R x = d R x * w R := by
  simp [Units.ext_iff]

theorem w_d (x : Rˣ) : w R * d R x = a R x * w R := by
  simp [Units.ext_iff]

theorem w_n (x : R) : w R * n R x = l R (-x) * w R := by
  simp [Units.ext_iff]

theorem w_l (x : R) : w R * l R x = n R (-x) * w R := by
  simp [Units.ext_iff]

theorem n_l (x y : R) (t : Rˣ) (ht : t.val = 1 + x*y) :
    n R x * l R y = l R (y * ↑t⁻¹) * a R t * d R t⁻¹ * n R (x * ↑t⁻¹) := by
  simp [Units.ext_iff, -map_inv]
  refine ⟨⟨ht.symm, by rw [mul_left_comm,Units.mul_inv,mul_one]⟩,?_⟩
  rw [← t.mul_inv, ht]; ring

theorem l_n (x y : R) (t : Rˣ) (ht : t.val = 1 + x*y) :
    l R x * n R y = n R (y * ↑t⁻¹) * d R t * a R t⁻¹ * l R (x * ↑t⁻¹) := by
  simp [Units.ext_iff, -map_inv]
  refine ⟨?_, by rw [mul_left_comm,Units.mul_inv,mul_one],by rw [add_comm,ht]⟩
  rw [← t.mul_inv, ht]; ring

lemma val_w_inv (R : Type*) [CommRing R] :
    (w R)⁻¹.val = !![0,1;-1,0] := by rfl

end G2

namespace GLq

variable (q : Nat.Primes)

theorem W_sq : W q ^ 2 = z q (-πq q) := by simp [sq,Units.ext_iff]

theorem val_W_inv : ((W q)⁻¹).val = !![0,(q.val : ℚ_[q])⁻¹;-1,0] := by
  rw [W,_root_.mul_inv_rev,← map_inv, Units.val_mul,G2.val_w_inv]
  simp [-map_inv]

theorem W_conj (g : GLq q) :
    (W q * g * (W q)⁻¹).val =
      !![g 1 1, -(g 1 0)*(q.val : ℚ_[q])⁻¹; -(g 0 1)*q.val, g 0 0] := by
  have hq : (q.val : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr q.prop.ne_zero
  rw [Units.val_mul,Units.val_mul,val_W_inv,val_W]
  conv => lhs; rw [eta_fin_two g.val]
  simp
  exact ⟨mul_comm ..,by rw [mul_comm _ (g 0 0),mul_assoc,mul_inv_cancel₀ hq,mul_one]⟩

theorem W_normal : W q ∈ Subgroup.normalizer (I q : Set (GLq q)) := by
  have h (g : GLq q) (hg : g ∈ I q) : W q * g * (W q)⁻¹ ∈ I q := by
    rw [I,mem_K0,mem_K,pow_one] at hg ⊢
    rw [map_mul,map_mul,map_inv,mul_comm _ g.det,mul_assoc g.det,mul_inv_cancel,mul_one,W_conj]
    have hu : ‖g 0 1‖ * r q ≤ r q :=
      mul_le_of_le_one_left (r_pos q).le (hg.1.1 ..)
    simp [Fin.forall_fin_two,norm_mul,-Padic.norm_p,-GeneralLinearGroup.val_det_apply,norm_q, hg.1.1, hg.1.2, hu, hu.trans (r_lt q).le]
    rw [← div_eq_mul_inv]
    exact (div_le_one (r_pos q)).mpr hg.2
  rw [Subgroup.mem_normalizer_iff]
  intro g
  refine ⟨h g, fun hg => ?_⟩
  have e := h _ hg
  have e' : W q * (W q * g * (W q)⁻¹) * (W q)⁻¹ =
      (W q)^2 * g * ((W q)^2)⁻¹ := by simp [sq,mul_assoc]
  rwa [e', W_sq, G2.z_comm,mul_assoc,mul_inv_cancel,mul_one] at e

end GLq
