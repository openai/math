module

public import OAI.NumberTheory.Transcendence.Groups.Chevalley.Line
public import OAI.NumberTheory.Transcendence.Groups.RSys.ChevalleyDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
public import OAI.NumberTheory.Transcendence.Groups.VecDescent

/-!
# Chevalley theorem

Line variants in sums of tensor powers. Completes the Chevalley interface.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix TPower
open scoped Kronecker

section

variable {a b c d R : Type*} [Fintype a] [Fintype b] [Fintype c] [Fintype d] [CommRing R]

/-- Restricting coordinates along `p` intertwines two operators. -/
def CoordAction (p : b → a) (A : Matrix a a R) (B : Matrix b b R) : Prop :=
  ∀ x, (A *ᵥ x) ∘ p = B *ᵥ x ∘ p

namespace CoordAction

variable {A : Matrix a a R} {B : Matrix b b R} {C : Matrix c c R} {D : Matrix d d R}
variable {p : b → a}

lemma trans {q : c → b} (hp : CoordAction p A B) (hq : CoordAction q B C) :
    CoordAction (p ∘ q) A C := by
  intro x
  rw [← Function.comp_assoc, hp, hq]
  rfl


lemma inl : CoordAction Sum.inl (fromBlocks A 0 0 B) A := by
  intro x; simp [fromBlocks_mulVec]

lemma inr : CoordAction Sum.inr (fromBlocks A 0 0 B) B := by
  intro x; simp [fromBlocks_mulVec]

lemma kronecker {q : d → c} (hp : CoordAction p A B) (hq : CoordAction q C D) :
    CoordAction (Prod.map p q) (A ⊗ₖ C) (B ⊗ₖ D) := by
  intro x
  induction x using vecTensor_induction with
  | tmul x y =>
    rw [kronecker_mulVec_vecTensor]
    change vecTensor ((A *ᵥ x) ∘ p) ((C *ᵥ y) ∘ q) =
      (B ⊗ₖ D) *ᵥ vecTensor (x ∘ p) (y ∘ q)
    rw [hp, hq, kronecker_mulVec_vecTensor]
  | add x y ih jh =>
    rw [mulVec_add, Pi.add_comp, ih, jh, ← mulVec_add]
    rfl

lemma of_equiv (e : b ≃ a) (h : ∀ i j, B i j = A (e i) (e j)) :
    CoordAction e A B := by
  intro x
  rw [show B = A.submatrix e e from Matrix.ext h,
    submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

lemma tmat_add (r s : ℕ) :
    CoordAction (Fin.appendEquiv r s).symm (tmat (Fin r) A ⊗ₖ tmat (Fin s) A)
      (tmat (Fin (r+s)) A) :=
  of_equiv _ fun _ _ => Fin.prod_univ_add _

end CoordAction
end

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Every coordinate is in a tensor-power piece of the expression. -/
lemma TensorExpr.Positive.project {e : TensorExpr} (h : e.Positive) (i : e.idx n) :
    ∃ (d : ℕ) (p : (Fin d → n) → e.idx n),
      i ∈ Set.range p ∧ ∀ g : GL n ℂ, CoordAction p (e.eval g).val (tmat (Fin d) g.val) := by
  induction h with
  | x =>
    let e := Equiv.piUnique (fun _ : Fin 1 => n)
    refine ⟨1, e, e.surjective i, fun _ => .of_equiv e fun _ _ => ?_⟩
    rw [tmat_apply, Fintype.prod_unique]
    rfl
  | one =>
    let e := Equiv.ofUnique (Fin 0 → n) Unit
    refine ⟨0, e, e.surjective i, fun g => .of_equiv e fun j k => ?_⟩
    change _ = (1 : Matrix Unit Unit ℂ) () ()
    simp [tmat_apply]
  | plus _ _ ih jh =>
    cases i with
    | inl i =>
      obtain ⟨d, p, ⟨j, rfl⟩, hp⟩ := ih i
      exact ⟨d, Sum.inl ∘ p, ⟨j, rfl⟩, fun g => .trans .inl (hp g)⟩
    | inr i =>
      obtain ⟨d, p, ⟨j, rfl⟩, hp⟩ := jh i
      exact ⟨d, Sum.inr ∘ p, ⟨j, rfl⟩, fun g => .trans .inr (hp g)⟩
  | tens _ _ ih jh =>
    obtain ⟨i, j⟩ := i
    obtain ⟨r, p, ⟨k, rfl⟩, hp⟩ := ih i
    obtain ⟨s, q, ⟨l, rfl⟩, hq⟩ := jh j
    obtain ⟨z, hz⟩ := (Fin.appendEquiv r s).symm.surjective (k, l)
    exact ⟨r+s, Prod.map p q ∘ (Fin.appendEquiv r s).symm,
      ⟨z, congrArg (Prod.map p q) hz⟩,
      fun g => ((hp g).kronecker (hq g)).trans (.tmat_add r s)⟩

variable (K : Type) [Field K] [Algebra K ℂ] (G : Subgroup (GL n ℂ))

/-- Chevalley in a sum of tensor powers. -/
theorem chevalley_powers
    (hz : ZClosed (SetLike.coe G)) (hd : DefinedOver K (SetLike.coe G)) :
    ∃ (ι : FI) (d : ι → ℕ) (w : ∀ i, (Fin (d i) → n) → K),
      w ≠ 0 ∧ (∀ i, algebraMap K ℂ ∘ w i ≠ 0) ∧ ∀ g, g ∈ G ↔
        ∃ a : ℂ, ∀ i, tmat (Fin (d i)) g.val *ᵥ (algebraMap K ℂ ∘ w i)
          = a • (algebraMap K ℂ ∘ w i) := by
  classical
  obtain ⟨e, v, he, hv, hn, hG⟩ := chevalley_line K G hz hd
  choose d p hs hp using (fun i : e.idx n => he.project i)
  have ext {x y : e.idx n → ℂ} (h : ∀ i, x ∘ p i = y ∘ p i) : x = y := by
    funext i
    obtain ⟨j, hj⟩ := hs i
    rw [← hj]
    exact congrFun (h i) j
  obtain ⟨w, rfl⟩ := isRationalPoint_vec_iff.mp hv
  let v := algebraMap K ℂ ∘ w
  let ι := {i : e.idx n // v ∘ p i ≠ 0}
  refine ⟨.of ι, fun i => d i, fun i => w ∘ p i, ?_, fun i => i.prop, fun g => ?_⟩
  · refine fun h => hn (ext fun i => by_contra fun hi => hi ?_)
    have hz : w ∘ p i = 0 := congrFun h ⟨i, hi⟩
    change algebraMap K ℂ ∘ (w ∘ p i) = 0
    rw [hz]
    exact funext fun _ => map_zero _
  · rw [hG, Submodule.mem_span_singleton]
    apply exists_congr
    intro a
    change a • v = (e.eval g).val *ᵥ v ↔
      ∀ i : ι, tmat _ g.val *ᵥ (v ∘ p i) = a • (v ∘ p i)
    constructor
    · intro ha i
      rw [← hp, ← ha]
      rfl
    · intro ha
      apply ext
      intro i
      rw [hp]
      change a • (v ∘ p i) = _
      by_cases hi : v ∘ p i = 0
      · rw [hi, mulVec_zero, smul_zero]
      exact (ha ⟨i, hi⟩).symm

theorem assemblyStepChevalley : Chevalley where
  line K _ _ G hz hd := by
    obtain ⟨e, v, _, h⟩ := chevalley_line K G hz hd
    exact ⟨e, v, h⟩
  powers K _ _ G hz hd := by
    obtain ⟨ι, d, w, hn, _, h⟩ := chevalley_powers K G hz hd
    exact ⟨ι, d, w, hn, h⟩
  homogeneous K _ _ G hz hd hs := by
    obtain ⟨ι, d, w, hn, hw, h⟩ := chevalley_powers K G hz hd
    have : ∃ k, d = fun _ => k := by
      obtain ⟨a, ha⟩ := (h _).mp (hs (.mk0 2 (by norm_num)))
      have e (i : ι) : (2 : ℂ) ^ d i = a := by
        specialize ha i
        change tmat _ ((2 : ℂ) • 1) *ᵥ _ = _ at ha
        rw [tmat_smul, tmat_one, smul_mulVec, one_mulVec, Fintype.card_fin] at ha
        exact smul_left_injective ℂ (hw i) ha
      obtain ⟨i, _⟩ := Function.ne_iff.mp hn
      refine ⟨d i, funext fun j => (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective ?_⟩
      exact_mod_cast (e j).trans (e i).symm
    obtain ⟨k, rfl⟩ := this
    exact ⟨ι, k, w, hn, h⟩
  transpose K _ _ G hz hd := by
    obtain ⟨ι, d, w, hn, _, h⟩ := chevalley_powers K (G.comap glDual)
      (hz.comap regular_glDual) (hd.comap (equivariant_glDual K))
    refine ⟨ι, d, w, hn, fun g => ?_⟩
    have hg := h ((glDual g)⁻¹)
    rw [Subgroup.mem_comap, map_inv, glDual_glDual, G.inv_mem_iff] at hg
    exact hg

end OAI.NumberTheory.Transcendence.Groups
