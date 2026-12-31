module

public import OAI.NumberTheory.Langlands.Param.IndDefs
public import OAI.NumberTheory.Langlands.ParamTwist
public import OAI.RepresentationTheory.Langlands.MackeyCondition.Mackey
public import OAI.RepresentationTheory.Langlands.InductionCosetSection
import OAI.NumberTheory.Langlands.FRep.InductionCharacter
import OAI.NumberTheory.Langlands.FRep.InductionRestriction
import OAI.NumberTheory.Langlands.FRep.Operations
import OAI.NumberTheory.Langlands.FRep.Continuity

/-!
# Induction of parameters

Along finite-index open embeddings; Mackey, projection and other basic formulas.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param
open scoped _root_.OAI.GroupTheory.Langlands
open RepresentationTheory.Langlands

variable {G H K : Type*} [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [SeparatelyContinuousMul G]
  (P Q : Param H) {f : H →ₜ* G}

section
variable (hf : GoodInd f)
include hf

theorem char_ind_rep [f.toMonoidHom.range.FiniteIndex] :
    (P.ind f).char = (P.rep.ind f.toMonoidHom).char := by
  rw [P.ind_of_isContinuous hf (P.isContinuous_rep.ind hf.isOpenEmbedding)]
  rfl

/-- Compute with any representative; no semisimplicity required. -/
theorem char_ind_of_char [f.toMonoidHom.range.FiniteIndex]
    (X : FRep ℂ H) (h : P.char = X.char) :
    (P.ind f).char = (X.ind f.toMonoidHom).char :=
  (P.char_ind_rep hf).trans (FRep.char_ind_eq hf.injective (P.char_rep.trans h))

theorem _root_.OAI.NumberTheory.Langlands.FRep.toParam_ind [f.toMonoidHom.range.FiniteIndex] {X : FRep ℂ H}
    (hc : X.IsContinuous) (hi : (X.ind f.toMonoidHom).IsContinuous) :
    (X.ind f.toMonoidHom).toParam hi = (X.toParam hc).ind f :=
  (ext (char_ind_of_char _ hf X rfl)).symm

theorem dim_ind : (P.ind f).dim = f.toMonoidHom.range.index * P.dim := by
  let := hf.finiteIndex
  rw [P.ind_of_isContinuous hf (P.isContinuous_rep.ind hf.isOpenEmbedding),
    FRep.dim_toParam, FRep.dim_ind _ hf.injective, dim_rep]

theorem char_ind [Fintype (G ⧸ f.toMonoidHom.range)]
    [DecidableEq (G ⧸ f.toMonoidHom.range)] (s : CosetSection f.toMonoidHom) (g : G) :
    (P.ind f).char g =
      ∑ i, if g • i = i then P.char (s.cocycle g i) else 0 := by
  let := hf.finiteIndex
  rw [P.char_ind_rep hf, FRep.char_ind _ hf.injective s, P.char_rep]

theorem char_ind_fixed (s : CosetSection f.toMonoidHom) (g : G)
    [Fintype {i : G ⧸ f.toMonoidHom.range // g • i = i}] :
    (P.ind f).char g =
      ∑ i : {i : G ⧸ f.toMonoidHom.range // g • i = i}, P.char (s.cocycle g i) := by
  let := hf.finiteIndex
  rw [P.char_ind_rep hf, FRep.char_ind_fixed _ hf.injective s, P.char_rep]

theorem char_ind_zero {g : G} (h : ∀ i : G ⧸ f.toMonoidHom.range, g • i ≠ i) :
    (P.ind f).char g = 0 := by
  let := hf.finiteIndex
  rw [P.char_ind_rep hf, FRep.char_ind_zero _ hf.injective h]

theorem ind_eq_zero : P.ind f = 0 ↔ P = 0 := by
  rw [← dim_eq_zero_iff, P.dim_ind hf, mul_eq_zero, or_iff_right hf.index_ne_zero,
    dim_eq_zero_iff]
end

section
variable (f)

@[simp] theorem ind_zero : (0 : Param H).ind f = 0 := by
  by_cases hf : GoodInd f
  · exact (ind_eq_zero _ hf).mpr rfl
  · exact ind_of_not_goodInd _ hf

@[simp] theorem ind_add : (P + Q).ind f = P.ind f + Q.ind f := by
  by_cases hf : GoodInd f
  · let := hf.finiteIndex
    apply ext
    rw [char_ind_of_char _ hf (P.rep.prod Q.rep) (by simp), char_add,
      P.char_ind_rep hf, Q.char_ind_rep hf, (P.rep.ind_prod _ _).char, FRep.char_prod]
  · simp [ind_of_not_goodInd _ hf]

/-- The additive map for `ind`. -/
def indHom : Param H →+ Param G where
  toFun x := x.ind f
  map_zero' := ind_zero ..
  map_add' _ _ := ind_add ..

@[simp] theorem indHom_apply (x : Param H) : (indHom f) x = x.ind f := rfl

@[simp] theorem ind_sum {ι : Type*} (s : Finset ι) (p : ι → Param H) :
    (∑ i ∈ s, p i).ind f = ∑ i ∈ s, (p i).ind f :=
  map_sum (indHom f) p s

@[simp] theorem ind_multiset_sum (s : Multiset (Param H)) :
    s.sum.ind f = (s.map (·.ind f)).sum :=
  map_multiset_sum (indHom f) s

@[simp] theorem ind_nsmul (n : ℕ) (x : Param H) :
    (n • x).ind f = n • x.ind f :=
  map_nsmul (indHom f) n x

theorem dual_ind [ContinuousInv G] [ContinuousInv H] : (P.ind f).dual = P.dual.ind f := by
  by_cases hf : GoodInd f
  · let := hf.finiteIndex
    ext
    rw [char_dual, P.char_ind_rep hf, char_ind_of_char _ hf P.rep.dual (by funext; simp),
      ← (P.rep.dual_ind hf.injective).char, FRep.char_dual]
  · simp [ind_of_not_goodInd _ hf]

variable (R : Param G)

/-- Projection formula. -/
theorem mul_ind : R * P.ind f = (R.comp f * P).ind f := by
  by_cases hf : GoodInd f
  · let := hf.finiteIndex
    apply ext
    rw [char_ind_of_char _ hf ((R.rep.comp f.toMonoidHom).tensor P.rep)
        (by funext; simp), ← (P.rep.tensor_ind _ _).char,
      char_mul, P.char_ind_rep hf, FRep.char_tensor, R.char_rep]
  · simp [ind_of_not_goodInd _ hf]

theorem ind_mul : P.ind f * R = (P * R.comp f).ind f := by
  rw [mul_comm, mul_ind, mul_comm]

theorem ind_comp : (R.comp f).ind f = R * (1 : Param H).ind f := by
  rw [mul_ind, mul_one]

open HasTime in
theorem twist_ind [HasTime G] [HasTime H] (ht : ∀ x, time (f x) = time x) (s : ℂ) :
    (P.ind f).twist s = (P.twist s).ind f := by
  have h : (expChar G s).comp f = expChar H s := by ext; simp [ht]
  rw [twist, mul_ind, comp_line, h]
  rfl

end

theorem ind_trans [SeparatelyContinuousMul K] {g : G →ₜ* K}
    (hf : GoodInd f) (hg : GoodInd g) : (P.ind f).ind g = P.ind (g.comp f) := by
  let := hf.finiteIndex
  let := hg.finiteIndex
  let := (hg.comp hf).finiteIndex
  apply ext
  rw [char_ind_of_char _ hg _ (P.char_ind_rep hf), P.char_ind_rep (hg.comp hf)]
  exact (P.rep.ind_trans _ _).char

@[simp] theorem ind_id (R : Param G) : R.ind (ContinuousMonoidHom.id G) = R := by
  have hf : GoodInd (ContinuousMonoidHom.id G) := .id
  let := hf.finiteIndex
  apply ext
  rw [R.char_ind_rep hf]
  exact R.rep.ind_id.char.trans R.char_rep

omit [SeparatelyContinuousMul G] in
theorem GoodInd.equiv (e : H ≃ₜ* G) : GoodInd (e : H →ₜ* G) := by
  refine ⟨e.toHomeomorph.isOpenEmbedding, ?_⟩
  have hr : (e : H →ₜ* G).toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.mpr e.surjective
  rw [hr]
  infer_instance

theorem ind_equiv (e : H ≃ₜ* G) : P.ind (e : H →ₜ* G) = P.comp e.symm := by
  let := (GoodInd.equiv e).finiteIndex
  apply ext
  rw [P.char_ind_rep (.equiv e)]
  refine (P.rep.ind_of_equiv e.toMulEquiv).char.trans ?_
  funext x
  rw [FRep.char_comp, char_comp, char_rep]
  rfl

theorem ind_comp_of_surjective (R : Param G) (hf : GoodInd f) (hs : Function.Surjective f) :
    (R.comp f).ind f = R := by
  let := hf.finiteIndex
  apply ext
  rw [char_ind_of_char _ hf (R.rep.comp f.toMonoidHom) (by funext; simp)]
  exact (R.rep.comp_ind_surjective hs).char.trans R.char_rep

theorem ind_conj {f' : H →ₜ* G} (hf : GoodInd f) (hf' : GoodInd f')
    (r : G) (h : ∀ z, f' z * r = r * f z) : P.ind f = P.ind f' := by
  let := hf.finiteIndex
  let := hf'.finiteIndex
  apply ext
  rw [P.char_ind_rep hf, P.char_ind_rep hf']
  exact (P.rep.ind_conj r h).char

section Mackey
variable {g : K →ₜ* G} {ι : Type} [Fintype ι]

theorem ind_split (hf : GoodInd f) (a : ι → K →ₜ* H)
    (r : ι → G) (hr : Function.Bijective (fun i => (r i : G ⧸ f.toMonoidHom.range)))
    (comm : ∀ i x, g x * r i = r i * f (a i x)) :
    (P.ind f).comp g = ∑ i, P.comp (a i) := by
  let := hf.finiteIndex
  have m := P.rep.ind_split (g := g.toMonoidHom) (f := f.toMonoidHom)
    hf.injective (fun i => (a i).toMonoidHom) r hr comm
  ext x
  rw [char_comp, P.char_ind_rep hf, char_sum]
  simpa using congrFun m.char x

variable [SeparatelyContinuousMul K]

theorem ind_mackey {A : ι → Type*} [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)]
    (a : ∀ i, A i →ₜ* H) (b : ∀ i, A i →ₜ* K)
    (hf : GoodInd f) (hb : ∀ i, GoodInd (b i))
    {r : ι → G} (mc : MackeyCondition f.toMonoidHom g.toMonoidHom
      (fun i => (a i).toMonoidHom) (fun i => (b i).toMonoidHom) r) :
    (P.ind f).comp g = ∑ i, (P.comp (a i)).ind (b i) := by
  let := hf.finiteIndex
  let := fun i => (hb i).finiteIndex
  ext x
  rw [char_comp, P.char_ind_rep hf]
  change ((P.rep.ind f.toMonoidHom).comp g.toMonoidHom).char x = _
  rw [(P.rep.ind_mackey mc).char, FRep.char_pi, char_sum]
  apply congrFun _ x
  apply Finset.sum_congr rfl
  intro i _
  exact (char_ind_of_char _ (hb i) _ (by funext; simp)).symm

theorem ind_restrict {A : Type*} [Group A] [TopologicalSpace A]
    {a : A →ₜ* H} {b : A →ₜ* K}
    (hf : GoodInd f) (hb : GoodInd b)
    (r : G) (comm : ∀ x, g (b x) * r = r * f (a x))
    (cover : ∀ z, ∃ t h, g t * r = z * f h)
    (stab : ∀ t h, g t * r = r * f h → ∃ x, b x = t ∧ a x = h) :
    (P.ind f).comp g = (P.comp a).ind b := by
  let := hf.finiteIndex
  let := hb.finiteIndex
  have m := P.rep.ind_restrict (f := f.toMonoidHom) (g := g.toMonoidHom)
    (a := a.toMonoidHom) (b := b.toMonoidHom) r comm cover stab
  ext
  rw [char_comp, P.char_ind_rep hf,
    char_ind_of_char _ hb (P.rep.comp a.toMonoidHom) (by funext; simp),
    ← m.char]
  rfl
end Mackey

theorem comp_ind_of_surjective (hf : GoodInd f) (hs : Function.Surjective f) :
    (P.ind f).comp f = P := by
  let a := fun _ : Unit => ContinuousMonoidHom.id H
  rw [ind_split _ hf a (fun _ => 1)]
  · simp [a]
  · refine ⟨fun _ _ _ => Subsingleton.elim .., fun x => ⟨(), ?_⟩⟩
    refine QuotientGroup.induction_on x ?_
    intro g
    exact QuotientGroup.eq.mpr (hs _)
  · simp [a]

section Box
variable [SeparatelyContinuousMul K]
open ContinuousMonoidHom

theorem comp_ind_fst (hf : GoodInd f) :
    (P.ind f).comp (fst G K) = (P.comp (fst H K)).ind (f.prodMap (.id K)) := by
  apply ind_restrict _ hf (hf.prodMap .id) 1
  · simp
  · intro g
    exact ⟨(g, 1), 1, by simp⟩
  · rintro ⟨g, k⟩ h he
    exact ⟨(h, k), by simpa using he.symm, rfl⟩

theorem ind_box (hf : GoodInd f) (R : Param K) :
    (P.ind f).box R = (P.box R).ind (f.prodMap (.id K)) := by
  rw [box, comp_ind_fst _ hf, ind_mul]
  rfl

end Box
end OAI.NumberTheory.Langlands.Param
