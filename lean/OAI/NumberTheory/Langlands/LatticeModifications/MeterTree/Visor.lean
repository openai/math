module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Scene
public import OAI.ArithmeticGeometry.Langlands.AinfBrackets

/-!
# Viewing Laurent-coordinate lattices in physical columns

Entrywise ghost embedding spans the descent locus, called visible here.
The visor at a frame and a phase sends lattices (after Laurent pullback)
into the column ambient. This file handles scaling by p and standard lattices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Visor

open ArithmeticGeometry.Langlands

open AG _root_.OAI.NumberTheory.Langlands.Witt Matrix

variable {p : ℕ} [Fact p.Prime] {n D : ℕ}

local notation "O" => unitBall (Tilt p (Cp p))
local notation "A" => AinfC p
local notation "L" => Laurent p O
local notation "R" => FrameC p
local notation "G" => Ghost p O

def shade : (Fin n → L) →ₗ[A] (Fin n → G) where
  toFun x i := algebraMap L G (x i)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' a x := funext fun i => map_smul (IsScalarTower.toAlgHom A L G) a (x i)

theorem shade_inj : Function.Injective (shade (p := p) (n := n)) := by
  have hi : Function.Injective (algebraMap L G) := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (p:A))]
    intro x y
    refine ⟨congrArg _, fun h => ?_⟩
    simp only [← IsScalarTower.algebraMap_apply] at h
    exact congrArg _ (Ghost.witt_injective p O h)
  exact fun _ _ h => funext fun i => hi (congrFun h i)

variable (p)

def turn (k : ℤ) : L ≃+* L := Laurent.congr (pfrobEquiv O p ^ k)
theorem turn_zero (x) : turn p 0 x = x := by
  change Laurent.map (pfrobPow O p 0) x = _
  rw [pfrobPow_zero, Laurent.map_id]; rfl

theorem turn_add (a b : ℤ) (x) : turn p (a+b) x = turn p a (turn p b x) := by
  change Laurent.map (pfrobPow O p _) x = _
  rw [pfrobPow_add, Laurent.map_comp]; rfl

theorem turn_one (x) : turn p 1 x = Laurent.frob x := by rw [turn, zpow_one]; rfl

theorem turn_of (k : ℤ) (x : A) :
    turn p k (algebraMap A L x) = algebraMap _ _ (boxPhi p k x) := by
  rw [boxPhi_eq, Witt.frob_zpow]
  exact Laurent.map_of _ _

theorem ray_turn (k : ℤ) (x : L) :
    ((Frame.frob : R ≃+* _) ^ k) (Frame.of x) = Frame.of (turn p k x) := by
  let f : R ≃+* R := Frame.frob
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, turn_zero]; rfl
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, turn_add, turn_one]
    change Frame.frob ((Frame.frob : R ≃+* _) ^ (k:ℤ) <| Frame.of x) = _
    rw [ih, Frame.frob_of]
  | pred k ih =>
    apply Frame.frob.injective
    rw [Frame.frob_of, ← turn_one, ← turn_add]
    change (f * f ^ (- (k:ℤ) - 1)) (Frame.of x) = _
    rw [← show f ^ (1 + (- (k:ℤ) - 1)) = _ from (zpow_add ..).trans
      (congrArg (· * _) (zpow_one _)), show 1 + (- (k:ℤ) - 1) = - (k:ℤ) by ring]
    exact ih

def ray (k : ℤ) : L →+* R := Frame.of.comp (turn p k).toRingHom

theorem ray_of (k) (x : A) :
    ray p k (algebraMap A L x) = algebraMap _ _ (boxPhi p k x) := by
  change Frame.of (turn p k _) = _
  rw [turn_of]; rfl

variable {p} {ι : Type} [Fintype ι] [DecidableEq ι] (e : Fin n ≃ ι) (k : ℤ)
  (Y : Fr p ι)

/-- Laurent coordinates into frame coordinates, reindex/twist/then change frame. -/
def beam : (Fin n → L) →ₛₗ[(boxPhi p k : A →+* A)] (ι → R) where
  toFun x := Y.val *ᵥ (ray p k ∘ x ∘ e.symm)
  map_add' x y := by
    rw [← mulVec_add]; exact congrArg _ (funext fun _ => map_add _ _ _)
  map_smul' a x := by
    rw [← mulVec_smul]
    refine congrArg _ (funext fun i => ?_)
    change ray p k (a • _) = boxPhi p k a • _
    rw [Algebra.smul_def, map_mul, Algebra.smul_def, ray_of]; rfl

lemma beam_inj : Function.Injective (beam e k Y) := by
  intro x y h
  have h' : ray p k ∘ x ∘ e.symm = ray p k ∘ y ∘ e.symm :=
    (Period.lin Y).injective h
  funext i
  apply (turn p k).injective
  apply Frame.of_injective
  change ray p k _ = ray p k _
  simpa using congrFun h' (e i)

def visible (X : Lat p n O) : Submodule A (ι → R) :=
  (X.sub.comap shade).map (beam e k Y)

lemma visible_mono : Monotone (visible e k Y) :=
  fun _ _ h => Submodule.map_mono (Submodule.comap_mono h)

/-- Image of integral vectors in Laurent. -/
def fromStd (x : Fin n → A) : Fin n → L := algebraMap _ _ ∘ x

lemma shade_std (x : Fin n → A) :
    shade (fromStd x) = (Lat.stdEquiv _ _ _ x).val :=
  funext fun i => (IsScalarTower.algebraMap_apply A L G (x i)).symm

lemma beam_std (x : Fin n → A) :
    beam e k Y (fromStd x) = Fr.cols Y.val (boxPhi p k ∘ x ∘ e.symm) := by
  rw [Fr.cols_apply]
  exact congrArg Y.val.mulVec (funext fun i => ray_of p k (x _))

lemma visible_std :
    visible e k Y (Lat.std ..) = columnsOf Y := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz⟩ := (Lat.stdEquiv ..).surjective ⟨shade x, hx⟩
    rw [← show fromStd z = x from shade_inj ((shade_std z).trans (congrArg Subtype.val hz)),
      beam_std]
    exact ⟨_, rfl⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨fromStd ((boxPhi p k).symm ∘ x ∘ e), ?_, ?_⟩
    · change shade _ ∈ (Lat.std p n O).sub
      rw [shade_std]; exact Subtype.property _
    · rw [beam_std]; congr 1; ext i : 1; simp

/-- On bounded lattices the pullback covers everything. -/
def Bounded (X : Lat p n O) := X.sub ≤ shade.range

lemma bounded_std : Bounded (Lat.std p n O) := by
  intro x hx
  obtain ⟨z, hz⟩ := (Lat.stdEquiv ..).surjective ⟨x, hx⟩
  exact ⟨fromStd z, (shade_std z).trans (congrArg Subtype.val hz)⟩

lemma p_shift : Function.Bijective (fun x : Fin n → L => p • x) := by
  let f : (Fin n → L) ≃ₗ[L] (Fin n → L) := LinearEquiv.smulOfUnit (Laurent.pu p O)
  rw [show (fun x : Fin n → L => p • x) = f from funext fun x =>
    (Nat.cast_smul_eq_nsmul L p x).symm]
  exact f.bijective

lemma mem_one (x : Fin n → L) (X : Lat p n O) :
    shade (p • x) ∈ (shrinkBy 1 X).sub ↔ shade x ∈ X.sub := by
  rw [Lat.mem_shrink, Lat.scale_neg, map_nsmul, ← Nat.cast_smul_eq_nsmul A, ← Lat.scale_one,
    LinearEquiv.symm_apply_apply]

lemma Bounded.mono {X Y : Lat p n O} (h : Bounded Y) (hxy : X ≤ Y) : Bounded X :=
  fun _ hx => h (hxy hx)

lemma Bounded.of_one {X : Lat p n O} (h : Bounded (shrinkBy 1 X)) : Bounded X := by
  intro x hx
  have hx' : Lat.scale 1 x ∈ (shrinkBy 1 X).sub := by
    rwa [Lat.mem_shrink, Lat.scale_neg, LinearEquiv.symm_apply_apply]
  obtain ⟨z, hz⟩ := h hx'
  obtain ⟨y, rfl⟩ := p_shift.surjective z
  refine ⟨y, (Lat.scale 1).injective ?_⟩
  rw [← hz, map_nsmul, Lat.scale_one, Nat.cast_smul_eq_nsmul]

lemma Bounded.shrink {X : Lat p n O} (h : Bounded X) (a : ℤ) :
    Bounded (shrinkBy a X) := by
  induction a using Int.induction_on with
  | zero => simpa
  | succ a ih =>
    rw [add_comm, shrinkBy_add]
    exact ih.mono (shrinkBy_one_le _)
  | pred a ih =>
    apply Bounded.of_one
    rwa [← shrinkBy_add, show 1 + (-(a:ℤ)-1) = -(a:ℤ) by ring]

lemma mem_visible_one (x : ι → R) (X : Lat p n O) :
    (p:ℚ) • x ∈ visible e k Y (shrinkBy 1 X) ↔ x ∈ visible e k Y X := by
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨y, rfl⟩ := p_shift.surjective z
    refine ⟨y, (mem_one _ _).mp hz, ?_⟩
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at h
    exact smul_right_injective _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, (mem_one y X).mpr hy, by rw [map_nsmul, Nat.cast_smul_eq_nsmul]⟩

lemma mem_visible (x : ι → R) (X : Lat p n O) (a : ℤ) :
    (p:ℚ)^a • x ∈ visible e k Y (shrinkBy a X) ↔ x ∈ visible e k Y X := by
  have hp : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  induction a using Int.induction_on with
  | zero => simp
  | succ a ih => rw [add_comm, shrinkBy_add, zpow_add₀ hp, zpow_one, mul_smul,
                      mem_visible_one]; exact ih
  | pred a ih =>
    rw [← mem_visible_one, ← mul_smul, ← zpow_one_add₀ hp, ← shrinkBy_add,
      show 1 + (-(a:ℤ)-1) = -(a:ℤ) by ring]; exact ih

lemma visible_shrink (X : Lat p n O) (a : ℤ) :
    visible e k Y (shrinkBy a X) =
      (visible e k Y X).map (((p:ℚ)^a) • LinearMap.id) := by
  ext x
  constructor
  · intro hx
    have hp : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have h : (p:ℚ)^a • ((p:ℚ)^a)⁻¹ • x = x := smul_inv_smul₀ (zpow_ne_zero _ hp) _
    exact ⟨_, (mem_visible _ _ _ _ X a).mp (h.symm ▸ hx), h⟩
  · rintro ⟨y, hy, rfl⟩; exact (mem_visible e k Y y X a).mpr hy

end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Visor
