module

public import OAI.NumberTheory.Langlands.MaxK
public import OAI.NumberTheory.Langlands.MGL.Binary
public import OAI.NumberTheory.Langlands.Uniformizer
public import Mathlib.RepresentationTheory.Basic
import OAI.NumberTheory.Langlands.MGL.BasicLemmas

/-!
# GL₂ Iwahori operators
-/

@[expose] public section

noncomputable section

/-!
## GL₂ Iwahori geometry
-/

namespace OAI.NumberTheory.Langlands.Iw2

open MGL Filter
open scoped Matrix Topology

variable {K : Type} [NontriviallyNormedField K]

local notation "G" => MGL 2 K

/-- Binary Levi element. -/
def d (x y : Kˣ) : MGL 1 K × MGL 1 K := (scalar _ x, scalar _ y)

def diag2 (x y : Kˣ) : G := block₂ 1 1 rfl (d x y)

variable (K) in
def w : G := long 2 K

def u (x : K) : G := column (fun _ => x)

lemma w_val : (w K).val = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w, long_apply]

lemma diag2_val (x y : Kˣ) :
    (diag2 x y).val = !![(x : K), 0; 0, (y : K)] := by
  let s := Blocks.bin 1 1 (show 1 + 1 = 2 from rfl)
  apply s.ext_slice
  rintro (_|_) (_|_) <;>
    simp only [diag2, s, slice_block₂_ul, slice_block₂_ll, slice_block₂_ur, slice_block₂_lr] <;>
    ext i j <;>
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _ <;>
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _ <;>
    simp [Blocks.slice_apply, d, coord_bin_last, coord_bin_castSucc]

lemma u_val (x : K) : (u x).val = !![1, x; 0, 1] := by
  let s := Blocks.bin 1 1 (show 1 + 1 = 2 from rfl)
  apply s.ext_slice
  rintro (_|_) (_|_) <;>
    simp only [u, column, s, slice_rad₂_ul, slice_rad₂_ur, slice_rad₂_ll, slice_rad₂_lr] <;>
    ext i j <;>
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _ <;>
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _ <;>
    simp [Blocks.slice_apply, coord_bin_last, coord_bin_castSucc]

@[simp] lemma diag2_mul (x y x' y' : Kˣ) :
    diag2 x y * diag2 x' y' = diag2 (x * x') (y * y') := by
  simp only [diag2, ← map_mul (block₂ ..), d, map_mul (scalar _)]
  rfl

@[simp] lemma diag2_inv (x y : Kˣ) :
    (diag2 x y)⁻¹ = diag2 x⁻¹ y⁻¹ := by
  simp only [diag2, ← map_inv (block₂ ..), d, map_inv (scalar _)]
  rfl

@[simp] lemma u_mul (x y : K) : u x * u y = u (x + y) := (column_add _ _).symm

@[simp] lemma u_inv (x : K) : (u x)⁻¹ = u (-x) := (column_neg _).symm

@[simp] lemma w_mul : w K * w K = 1 := by simp [w, long_mul_long]

@[simp] lemma w_inv : (w K)⁻¹ = w K := by simp [w, inv_long]

lemma w_diag2 (x y : Kˣ) : w K * diag2 x y = diag2 y x * w K := by
  apply Units.ext
  simp [w_val, diag2_val]

lemma diag2_self (x : Kˣ) : diag2 x x = scalar _ x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag2_val]

variable [LocalFld K] [IsUltrametricDist K]

local notation "ϖ" => uniformizer K

variable (K)

/-- Positive diagonal element. -/
def a : G := diag2 ϖ 1

/-- Affine swap. -/
def t : G := w K * a K

lemma t_mul : t K * t K = scalar _ ϖ := by
  rw [t, a, w_diag2, mul_assoc]
  rw [← w_diag2 _ (1 : Kˣ), ← mul_assoc (w K), w_mul, one_mul, diag2_mul, mul_one, one_mul,
    diag2_self]

local notation "L" => maxK 2 K

/-- Upper Iwahori. -/
def I : Subgroup G := L ⊓ (L).comap ((MulAut.conj (t K)).toMonoidHom)

lemma open_I : IsOpen (I K : Set G) :=
  (isOpen_maxK _ _).inter ((isOpen_maxK _ _).preimage
    (show Continuous (fun g : G => t K * g * (t K)⁻¹) by fun_prop))

lemma I_le : I K ≤ L := inf_le_left

lemma compact_I : IsCompact (I K : Set G) :=
  (isCompact_maxK _ _).of_isClosed_subset ((I K).isClosed_of_isOpen (open_I K)) (I_le K)

variable {K}

lemma conj_conj_t (g : G) :
    t K * (t K * g * (t K)⁻¹) * (t K)⁻¹ = g := by
  rw [← mul_assoc, ← mul_assoc, mul_assoc, ← mul_inv_rev, t_mul,
    Matrix.GeneralLinearGroup.scalar_commute, mul_inv_cancel_right]

lemma t_normal {g : G} (hg : g ∈ I K) : t K * g * (t K)⁻¹ ∈ I K :=
  ⟨hg.2, show t K * (t K * g * (t K)⁻¹) * (t K)⁻¹ ∈ L from
    (conj_conj_t g).symm ▸ hg.1⟩

private lemma conj_t (g : G) :
    (t K * g * (t K)⁻¹).val = !![g.val 1 1, g.val 1 0 * (ϖ : K)⁻¹;
      (ϖ : K) * g.val 0 1, g.val 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [t, a, w_val, diag2_val, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  field_simp

lemma mem_I {g : G} : g ∈ I K ↔ g ∈ L ∧ ‖g.val 1 0‖ < 1 := by
  change g ∈ L ∧ t K * g * (t K)⁻¹ ∈ L ↔ _
  apply and_congr_right
  intro hg
  rw [mem_maxK_iff_det]
  have he : (t K * g * (t K)⁻¹).val.det = g.val.det := by
    change (det (t K * g * (t K)⁻¹) : K) = (det g : K)
    simp
  rw [he, and_iff_left (norm_det_of_mem_maxK hg), conj_t]
  have hp : 0 < ‖(ϖ : K)‖ := norm_pos_iff.mpr (ϖ).ne_zero
  constructor
  · intro h
    refine lt_of_le_of_lt ?_ (norm_uniformizer_lt_one K)
    simpa [mul_inv_le_iff₀ hp] using h 0 1
  · intro h i j
    have hl : ‖g.val 1 0‖ ≤ ‖(ϖ : K)‖ := by
      rw [← ord_le_ord, ord_uniformizer]
      have := ord_pos.mpr h
      generalize ord K (g.val 1 0) = z at this ⊢
      induction z
      · exact le_top
      · norm_cast at *
    fin_cases i <;> fin_cases j <;> simp
    · exact norm_le_one_of_mem_maxK hg _ _
    · simpa [mul_inv_le_iff₀ hp] using hl
    · exact (mul_le_of_le_one_left (norm_nonneg _) (norm_uniformizer_lt_one K).le).trans (norm_le_one_of_mem_maxK hg _ _)
    · exact norm_le_one_of_mem_maxK hg _ _

lemma u_mem {x : K} (hx : ‖x‖ ≤ 1) : u x ∈ I K := by
  rw [mem_I, mem_maxK_iff_det, u_val]
  refine ⟨⟨fun i j => ?_, by simp⟩, by simp⟩
  fin_cases i <;> fin_cases j <;> simp [hx]

lemma diag2_mem {x y : Kˣ} (hx : ‖(x : K)‖ = 1) (hy : ‖(y : K)‖ = 1) :
    diag2 x y ∈ I K := by
  rw [mem_I, mem_maxK_iff_det, diag2_val]
  refine ⟨⟨fun i j => ?_, by simp [hx, hy]⟩, by simp⟩
  fin_cases i <;> fin_cases j <;> simp [hx, hy]

lemma a_u (x : K) : a K * u x = u ((ϖ : K) * x) * a K := by
  apply Units.ext
  simp [a, diag2_val, u_val]

lemma a_pow_u (k : ℕ) (x : K) :
    a K ^ k * u x = u ((ϖ : K) ^ k * x) * a K ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_assoc, ih, ← mul_assoc, a_u, mul_assoc, mul_assoc (ϖ : K)]

omit [LocalFld K] [IsUltrametricDist K]

lemma u_unip (x : K) : u x ∈ (Blocks.bin 1 1 (show 1 + 1 = 2 from rfl)).unipotent K :=
  rad₂_mem_unipotent ..

lemma exists_u {g : G}
    (hg : g ∈ (Blocks.bin 1 1 (show 1 + 1 = 2 from rfl)).unipotent K) :
    ∃ x : K, u x = g := by
  obtain ⟨z, hz⟩ := (radEquiv 1 1 rfl).surjective ⟨g, hg⟩
  refine ⟨z.toAdd 0 0, ?_⟩
  have : Matrix.replicateCol (Fin 1) (fun _ : Fin 1 => z.toAdd 0 0) = z.toAdd := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  rw [u, column, this]
  exact congrArg Subtype.val hz

end OAI.NumberTheory.Langlands.Iw2

/-!
## Cosets K/I

Representatives 1 and u(z)w for z running through residues.
-/

namespace OAI.NumberTheory.Langlands.Iw2

open MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

local notation "G" => MGL 2 K
local notation "L" => maxK 2 K
local notation "ϖ" => uniformizer K
local notation "q" => resCard K

/-- Representatives of residue classes. -/
def rep (x : resField K) : integers K :=
  (IsLocalRing.residue_surjective x).choose

def coset : Option (resField K) → G
  | none => 1
  | some x => u (rep x : K) * w K

omit [LocalFld K] in
lemma rep_norm (x : resField K) : ‖(rep x : K)‖ ≤ 1 :=
  integers.norm_le_one _

omit [LocalFld K] in
lemma rep_close (x : resField K) (y : integers K) :
    ‖(y : K) - (rep x : K)‖ < 1 ↔ IsLocalRing.residue _ y = x := by
  change ‖((y - rep x : integers K) : K)‖ < 1 ↔ _
  have : IsLocalRing.residue _ (rep x) = x :=
    (IsLocalRing.residue_surjective x).choose_spec
  rw [← integers.mem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_sub,
      this, sub_eq_zero]

lemma coset_mem (x : Option (resField K)) : coset x ∈ L := by
  cases x with
  | none => exact (L).one_mem
  | some x => exact (L).mul_mem (I_le K (u_mem (rep_norm x))) long_mem_maxK

private lemma none_some (x : resField K) : coset (some x) ∉ I K := by
  simp [mem_I, coset, u_val, w_val]

lemma coset_inj {x y : Option (resField K)} (h : (coset x)⁻¹ * coset y ∈ I K) :
    x = y := by
  rcases x with _|x <;> rcases y with _|y
  · rfl
  · exact (none_some y (by simpa [coset] using h)).elim
  · exact (none_some x (by simpa [coset] using (I K).inv_mem h)).elim
  · have := (mem_I.mp h).2
    simp [coset, u_val, w_val] at this
    have he := (rep_close x (rep y)).mp (by simpa [sub_eq_add_neg, add_comm] using this)
    rw [show IsLocalRing.residue _ (rep y) = y from
      (IsLocalRing.residue_surjective y).choose_spec] at he
    rw [he]

lemma exists_coset {g : G} (hg : g ∈ L) : ∃ x, (coset x)⁻¹ * g ∈ I K := by
  rcases (norm_le_one_of_mem_maxK hg 1 0).lt_or_eq with h|h
  · exact ⟨none, by simpa [coset] using mem_I.mpr ⟨hg, h⟩⟩
  let y : integers K := ⟨g.val 0 0 / g.val 1 0, by
    rw [mem_integers, norm_div, h, div_one]; exact norm_le_one_of_mem_maxK hg ..⟩
  let x := IsLocalRing.residue _ y
  refine ⟨some x, mem_I.mpr ⟨(L).mul_mem ((L).inv_mem (coset_mem _)) hg, ?_⟩⟩

  have eq : ((coset (some x))⁻¹ * g).val 1 0 =
      ((y : K) - (rep x : K)) * g.val 1 0 := by
    have h0 : g.val 1 0 ≠ 0 := norm_pos_iff.mp (h.symm ▸ zero_lt_one)
    simp [coset, w_val, u_val, Matrix.mul_apply, Fin.sum_univ_two, y]
    rw [sub_mul, div_mul_cancel₀ _ h0]
    ring
  rw [eq, norm_mul, h, mul_one]
  exact (rep_close x y).mpr rfl

lemma coset_perm {g : G} (hg : g ∈ L) :
    ∃ e : Equiv.Perm (Option (resField K)), ∀ x, (coset (e x))⁻¹ * (g * coset x) ∈ I K := by
  choose f hf using fun x => exists_coset ((L).mul_mem hg (coset_mem x))
  refine ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp ?_), hf⟩
  intro x y hxy
  apply coset_inj
  have h := hf x
  rw [hxy] at h
  simpa [← mul_assoc] using (I K).mul_mem ((I K).inv_mem h) (hf y)

end OAI.NumberTheory.Langlands.Iw2

/-!
## Iwahori operators

We use unnormalized `U`, a sum of q actions.
-/

namespace OAI.NumberTheory.Langlands.Iw2

open MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

local notation "G" => MGL 2 K
local notation "L" => maxK 2 K
local notation "ϖ" => uniformizer K
local notation "q" => resCard K

variable (K) in
@[instance_reducible]
def residues : Fintype (resField K) := Fintype.ofFinite _

attribute [local instance] residues

lemma card_residues : Fintype.card (resField K) = q := Nat.card_eq_fintype_card.symm

section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (MGL 2 K) V)

/-- On Iwahori-fixed vectors, sum of translates into spherical vectors. -/
def P : Module.End ℂ V := ∑ z, ρ (coset z)

/-- U operator; restricts to Iwahori-fixed vectors. -/
def U : Module.End ℂ V := ∑ z : resField K, ρ (u (rep z : K) * a K)

def Fixed (x : V) : Prop := ∀ g ∈ I K, ρ g x = x

lemma P_apply (x : V) : P ρ x = ∑ z, ρ (coset z) x := by
  simp [P]

lemma U_apply (x : V) :
    U ρ x = ∑ z : resField K, ρ (u (rep z : K) * a K) x := by
  simp [U]

lemma P_t (x : V) : P ρ (ρ (t K) x) = ρ (t K) x + U ρ x := by
  rw [P_apply, Fintype.sum_option, U_apply]
  simp only [← Module.End.mul_apply, ← map_mul]
  simp only [coset, one_mul, t, mul_assoc]
  simp only [← mul_assoc (w K), w_mul, one_mul]

variable {ρ} {x : V}

lemma Fixed.fix_P (hx : Fixed ρ x) (g) (hg : g ∈ L) : ρ g (P ρ x) = P ρ x := by
  rw [P_apply, map_sum]
  obtain ⟨e, he⟩ := coset_perm hg
  refine Fintype.sum_equiv e _ _ fun z => ?_
  have := congrArg (ρ (coset (e z))) (hx _ (he z))
  rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, map_mul] at this

lemma Fixed.act_t (hx : Fixed ρ x) : Fixed ρ (ρ (t K) x) := by
  intro g hg
  have := congrArg (ρ (t K)) (hx _ (t_normal hg))
  have e : g * t K = t K * (t K * g * (t K)⁻¹) := by
    apply mul_right_cancel (b := (t K)⁻¹)
    rw [conj_conj_t, mul_inv_cancel_right]
  rw [← Module.End.mul_apply, ← map_mul, ← e, map_mul] at this
  exact this

lemma Fixed.apply_U (hx : Fixed ρ x) : Fixed ρ (U ρ x) := by
  intro g hg
  have := hx.act_t.fix_P g (I_le K hg)
  rwa [P_t, map_add, hx.act_t g hg, add_right_inj] at this

lemma Fixed.eq_zero (hx : Fixed ρ x) (h : U ρ x = 0) : x = 0 := by
  have ht : P ρ (ρ (t K) x) = ρ (t K) x := by rw [P_t, h, add_zero]
  have hf (z : Option (resField K)) : ρ (coset z) (ρ (t K) x) = ρ (t K) x := by
    rw [← ht]
    exact hx.act_t.fix_P _ (coset_mem z)
  rw [P_apply] at ht
  simp [hf, card_residues] at ht

  rw [add_smul, one_smul, add_eq_right, ← Nat.cast_smul_eq_nsmul ℂ] at ht
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (one_lt_resCard K).ne_zero
  have := congrArg (ρ (t K)⁻¹) ((smul_eq_zero.mp ht).resolve_left hq)
  simpa [← Module.End.mul_apply, ← map_mul] using this

lemma Fixed.eq_zero_pow (hx : Fixed ρ x) (n : ℕ) (h : (U ρ ^ n) x = 0) : x = 0 := by
  induction n generalizing x with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ] at h
    exact hx.eq_zero (ih hx.apply_U h)

variable {V' : Type*} [AddCommGroup V'] [Module ℂ V']
  {ρ' : Representation ℂ (MGL 2 K) V'} (f : V →ₗ[ℂ] V')

lemma Fixed.map (hx : Fixed ρ x) (hf : ∀ g v, f (ρ g v) = ρ' g (f v)) :
    Fixed ρ' (f x) := by
  intro g hg
  rw [← hf, hx g hg]

lemma map_U (hf : ∀ g v, f (ρ g v) = ρ' g (f v)) :
    f (U ρ x) = U ρ' (f x) := by
  simp [U_apply, map_sum, hf]

end

end OAI.NumberTheory.Langlands.Iw2
