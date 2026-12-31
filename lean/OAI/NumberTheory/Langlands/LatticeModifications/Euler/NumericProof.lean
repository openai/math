module

public import OAI.NumberTheory.Langlands.LatticeModifications.Euler.Nil
public import OAI.NumberTheory.Langlands.LatticeModifications.Euler.Projective

import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Volume formula in Euler numerical convention
-/

@[expose] public section
noncomputable section
open CategoryTheory Finset
namespace OAI.NumberTheory.Langlands.LatticeModifications.Euler
open AG Space Vol DirSpace

variable {k : Type} [Field k] {X Y : Space k} {ι : Type} {d : ℕ}

section Base

variable [Grass.API] {Z : Space k} {p : Y ⟶ X} {E : QC X} {n : ℕ}
  {q : Z ⟶ Y} {r : Z ⟶ ProjB E}

lemma ProperDim.proj_bc (h : ProperDim Y d) (he : E.HasRank n)
    (sq : IsPullback r q (Grass.π E 1) p) :
    ProperDim Z (d+(n-1)) :=
  (h.proj (he.pull p)).iso
    (IsPullback.isoIsPullback _ _ sq (Grass.isPullback p E 1)).hom

lemma deg_hyper_bc [HigherAPI] [PBPushAPI]
    (h : Proper (toPt Y)) (he : E.HasRank n) (sq : IsPullback r q (Grass.π E 1) p)
    (a : R Y) {m : ℕ} (hm : m < n) :
    deg Z (bc q a * c ((ProjB.O1 E).pull r).cls ^ m) = deg Y a := by
  let sq' := Grass.isPullback p E 1
  let i := (IsPullback.isoIsPullback _ _ sq sq').hom
  calc
    _ = deg Z (bc i (bc (Grass.π _ 1) a * c (ProjB.O1 ((QC.pull p).obj E)).cls ^ m)) := ?_
    _ = _ := by
      rw [deg_iso ((prop_proj (he.pull p)).comp h), deg_hyper (he.pull p) h _ hm]
  have eq : Pic.pull i (ProjB.O1 ((QC.pull p).obj E)).cls = ((ProjB.O1 E).pull r).cls := by
    have e : i ≫ Grass.pullback p E 1 = r := IsPullback.isoIsPullback_hom_fst ..
    rw [Pic.pull_cls, ← e]
    rfl
  have eq' : i ≫ Grass.π _ 1 = q := IsPullback.isoIsPullback_hom_snd ..
  rw [map_mul (bc i), ← bc_comp, eq', map_pow, bc_c, eq]

end Base

variable [fi : Fintype ι] {E : ι → QC X} {n : ι → ℕ}

lemma ProperDim.dir [Grass.API] (h : ProperDim X d) (he : ∀ i, (E i).HasRank (n i)) :
    ProperDim (DirSpace E) (dirDim n d) := by
  classical
  induction ι, fi using wide.inductionF with
  | empty =>
    rw [dirDim, univ_eq_empty, sum_empty, add_zero]
    exact h.iso (π _)
  | step ι ih =>
    let i : ι := Classical.ofNonempty
    have g := ih i (E := fun j => E j) (n := fun j => n j) (fun j => he j)
    rw [dirDim, Fintype.sum_eq_add_sum_subtype_ne _ i, add_comm (n i - 1), ← add_assoc]
    exact g.proj_bc (he i) (wide.isPullback _ i)

def monomial (E : ι → QC X) (a : R X) (b : ι → ℕ) : R (DirSpace E) :=
  bc (π E) a * ∏ i, hyper E i ^ b i


lemma monomial_bc (p : Y ⟶ X) (a : R X) (b : ι → ℕ) :
    bc (DirSpace.pullback E p) (monomial E a b) =
      monomial (fun i => (QC.pull p).obj (E i)) (bc p a) b := by
  rw [monomial, monomial, map_mul, map_prod, ← bc_comp, ← bc_comp]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun i _ => ?_)
  · rfl
  · rw [map_pow, hyper, bc_c, Pic.pull_cls]
    rfl

lemma Same.monomial {a a' : R X} {t : ℕ} (h : Same t a a') (b : ι → ℕ) :
    Same (t + ∑ i, b i) (Euler.monomial E a b) (Euler.monomial E a' b) := by
  classical
  apply (h.pull _).mul
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, prod_empty]
    exact refl (by simp)
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact mul (by simpa [hyper] using (c_same (O1 E i).cls).pow (b i)) ih

open Classical in
lemma monomial_factor (i : ι) (a : R X) (b : ι → ℕ) :
    monomial E a b =
      bc (wide.tail _ i) (monomial (fun j : wide.Tail i => E j) a (fun j => b j)) *
        hyper E i ^ b i := by
  rw [monomial, Fintype.prod_eq_mul_prod_subtype_ne _ i, mul_comm (hyper _ _ ^ _), ← mul_assoc,
      monomial, map_mul, map_prod, ← bc_comp]
  congr 1
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun j _ => ?_)
  · rfl
  · rw [map_pow, hyper, hyper, bc_c, Pic.pull_cls]
    rfl

variable [Grass.API] [HigherAPI] [PBPushAPI]

section Degree

variable (h : ProperDim X d) (he : ∀ i, (E i).HasRank (n i))
include h he

open Classical in
lemma deg_remove (a : R X) (b : ι → ℕ) (i : ι) (hi : b i < n i) :
    deg _ (monomial E a b) =
      deg _ (monomial (fun j : wide.Tail i => E j) a (fun j => b j)) := by
  rw [monomial_factor i]
  have g := h.dir (fun j : wide.Tail i => he j)
  exact deg_hyper_bc g.proper (he i) (wide.isPullback _ i) _ hi

lemma deg_index_zero (hn : ∀ i, 0 < n i) (a : R X) :
    deg _ (monomial E a (fun i => n i - 1)) = deg X a := by
  classical
  induction ι, fi using wide.inductionF with
  | empty =>
    rw [monomial, univ_eq_empty, prod_empty, mul_one, deg_iso h.proper]
  | step ι ih =>
    let i : ι := Classical.ofNonempty
    rw [deg_remove h he _ _ i (Nat.sub_lt (hn i) (by decide))]
    exact ih i (n := fun j => n j) (fun j => he j) (fun j => hn j)


lemma deg_deficient [ProperAPI] [GLengthExact k] {a : R X} {t : ℕ} (ha : a ∈ I X ^ t)
    {b : ι → ℕ} (ht : t + ∑ i, b i = dirDim n d) (hb : ∃ i, b i < n i - 1) :
    deg _ (monomial E a b) = 0 := by
  classical
  obtain ⟨i,hi⟩ := hb
  rw [deg_remove h he _ _ i (by omega)]
  have g := h.dir (fun j : wide.Tail i => he j)
  have le : dirDim (fun j : wide.Tail i => n j) d + 1 ≤ t + ∑ j : wide.Tail i, b j := by
    rw [dirDim, Fintype.sum_eq_add_sum_subtype_ne _ i, Fintype.sum_eq_add_sum_subtype_ne
        (fun j => n j - 1) i] at ht
    change t + (b i + ∑ j : wide.Tail i, b j) =
      d + (n i - 1 + ∑ j : wide.Tail i, (n j - 1)) at ht
    change d + (∑ j : wide.Tail i, (n j - 1)) + 1 ≤ _
    omega
  exact deg_vanish g ((Ideal.pow_le_pow_right le) ((Same.refl ha).monomial _).left)

end Degree

omit [Grass.API] [HigherAPI] [PBPushAPI] in
lemma Same.dp {H H' : R X} (h : Same 1 H H') (n : ℕ) :
    Same n (Vol.dp n H) (Vol.dp n H') := by
  apply smul
  simpa using h.pow n

variable [ProperAPI] [GLengthExact k]

lemma volume_rule (C : Cycle X d) (he : ∀ i, (E i).HasRank (n i)) (hn : ∀ i, 0 < n i)
    {H : R X} (h : H ∈ I X) : Rule E C n H := by
  constructor
  · intro t b ht hb
    rw [← map_dp]
    change dirIntegral E C (monomial E _ b) = 0
    have hh : Same 1 H H := Same.refl (by rwa [pow_one])
    unfold dirIntegral
    induction C with
    | nil => simp
    | cons p C ih =>
      rw [List.map_cons, List.sum_cons, LinearMap.add_apply, ih, add_zero,
        LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, monomial_bc,
        deg_deficient p.good (fun i => (he i).pull p.f) ((hh.dp t).pull p.f).left ht hb,
        smul_zero]
  · rw [mixed, ← map_dp]
    simp only [Pi.zero_apply, add_zero]
    change dirIntegral E C (monomial E _ _) = _
    unfold integral dirIntegral
    induction C with
    | nil => simp
    | cons p C ih =>
      rw [List.map_cons, List.sum_cons, LinearMap.add_apply, ih, List.map_cons, List.sum_cons,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        monomial_bc, deg_index_zero p.good (fun i => (he i).pull p.f) hn]
      rfl

theorem formula [DecidableEq ι] (C : Cycle X d) (he : ∀ i, (E i).HasRank (n i))
    (hn : ∀ i, 0 < n i) {H : R X} (h : H ∈ I X) {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    Formula E C n H w :=
  (volume_rule C he hn h).formula _ _ _ _ hn hw

end OAI.NumberTheory.Langlands.LatticeModifications.Euler

namespace OAI.NumberTheory.Langlands.LatticeModifications.Euler

open AG Space Vol
open scoped TensorProduct

variable {k : Type} [Field k] {X : Space k}

/-! ## Using real divisor classes -/

abbrev qSub (X : Space k) : Submodule ℝ (R X) :=
  (I X ^ 2).restrictScalars ℝ

def first : Pic X →+ R X ⧸ qSub X where
  toFun x := (qSub X).mkQ (c x)
  map_zero' := by rw [c_zero, map_zero]
  map_add' x y := by
    rw [← map_add]
    exact (Submodule.Quotient.eq _).mpr (c_same_add x y).diff

def firstReal : ℝ ⊗[ℤ] Pic X →ₗ[ℝ] R X ⧸ qSub X :=
  first.toIntLinearMap.liftBaseChange ℝ

/-- Representative of the first Chern class. -/
structure Rep (H : ℝ ⊗[ℤ] Pic X) (a : R X) : Prop where
  mem : a ∈ I X
  eq : (qSub X).mkQ a = firstReal H

namespace Rep
variable {H K : ℝ ⊗[ℤ] Pic X} {a b : R X}

lemma same (h : Rep H a) (g : Rep H b) : Same 1 a b :=
  ⟨by rw [pow_one]; exact h.mem, (Submodule.Quotient.eq _).mp (h.eq.trans g.eq.symm)⟩

lemma zero : Rep 0 (0 : R X) := ⟨zero_mem _, by simp⟩

lemma add (h : Rep H a) (g : Rep K b) : Rep (H+K) (a+b) :=
  ⟨add_mem h.mem g.mem, by rw [map_add, map_add, h.eq, g.eq]⟩

lemma smul (r : ℝ) (h : Rep H a) : Rep (r • H) (r • a) :=
  ⟨((I X).restrictScalars ℝ).smul_mem _ h.mem, by rw [map_smul, map_smul, h.eq]⟩

lemma tmul (r : ℝ) (x : Pic X) : Rep (r ⊗ₜ[ℤ] x) (r • c x) :=
  ⟨((I X).restrictScalars ℝ).smul_mem _ (c_mem x), by
    rw [map_smul, firstReal, LinearMap.liftBaseChange_tmul]; rfl⟩

end Rep

lemma exists_rep (H : ℝ ⊗[ℤ] Pic X) : ∃ a, Rep H a := by
  induction H using TensorProduct.inductionOn with
  | tmul => exact ⟨_,.tmul ..⟩
  | add _ _ ha hb =>
    obtain ⟨_, ha⟩ := ha
    obtain ⟨_, hb⟩ := hb
    exact ⟨_, ha.add hb⟩

/-! ## Main statement with side obligations -/

variable (k)

structure Theorem : Prop where
  /-- top intersection is well-defined -/
  wellDef {X : Space k} {n : ℕ} (h : ProperDim X n) {a b : R X} (hab : Same n a b) :
    deg X a = deg X b
  /-- Euler inputs finite and bounded -/
  finite {X : Space k} (hp : Proper (toPt X)) (L : QC.Line X) :
    (∀ i, Module.Finite k (L.sheaf.H i)) ∧ (∃ d : ℕ, ∀ i ≥ d, Limits.IsZero (L.sheaf.H i))
  /-- Properness and dimension bound for direction spaces -/
  dir {X : Space k} {ι : Type} [Fintype ι] {E : ι → QC X} {n : ι → ℕ} {d : ℕ}
    (h : ProperDim X d) (he : ∀ i, (E i).HasRank (n i)) :
    ProperDim (DirSpace E) (dirDim n d)
  /-- Contact volume formula -/
  formula {X : Space k} {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : ι → QC X} {n : ι → ℕ} {d : ℕ} (C : Cycle X d) (he : ∀ i, (E i).HasRank (n i))
    (hn : ∀ i, 0 < n i) {H : R X} (h : H ∈ I X) {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    Formula E C n H w

theorem theorem_of_API [Grass.API] [HigherAPI] [PBPushAPI] [ProperAPI] [GLengthExact k] :
    Theorem k where
  wellDef h _ _ hab := hab.deg_eq h
  finite {X} hp L := by
    have := hp.ftSep
    obtain ⟨d, hd⟩ := HigherAPI.cd_coh X
    exact ⟨hp.finite_H L.isLine.isBundle.isFinite, d, fun i hi => hd i hi _⟩
  dir h he := h.dir he
  formula C he hn _ h _ hw := formula C he hn h hw

end OAI.NumberTheory.Langlands.LatticeModifications.Euler

