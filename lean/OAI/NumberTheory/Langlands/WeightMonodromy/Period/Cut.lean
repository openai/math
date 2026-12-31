module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Adapt
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Setup
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Scaled

/-!
# Adapted bases and coinvariants

We have an ambient space V, a based lattice, and a surjection π from V to
the WD coinvariants. Its kernel is a coordinate subspace. In rank tests
a second subspace (inverse image of a polynomial image) is coordinate as well.

Translate these data into the projected matrix identities of the static Sheet.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Module Matrix

variable {K V ι : Type} [NormedField K]
  [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]

def cut (b : Basis ι K V) (s : Finset ι) : End K V := Matrix.toLin b b (proj s)

variable {b : Basis ι K V} {W : Submodule K V} {s : Finset ι}

lemma cut_matrix : LinearMap.toMatrix b b (cut b s) = proj s :=
  LinearMap.toMatrix_toLin _ _ _

lemma coord_cut (b : Basis ι K V) (s : Finset ι) (i) (x) :
    b.coord i (cut b s x) = if i ∈ s then b.coord i x else 0 := by
  change b.repr _ i = if i ∈ s then b.repr x i else 0
  rw [← LinearMap.toMatrix_mulVec_repr b b, cut_matrix, proj, mulVec_diagonal]
  split <;> simp

lemma Adapted.cut_mem (h : Adapted b W s) (x) : cut b s x ∈ W :=
  (h _).mpr fun i hi => by rw [coord_cut, ite_eq_right hi]

lemma Adapted.fixed (h : Adapted b W s) {x} (hx : x ∈ W) : cut b s x = x := by
  apply b.equivFun.injective
  funext i
  change b.coord i _ = b.coord i _
  rw [coord_cut]; split
  · rfl
  · exact ((h x).mp hx i ‹_›).symm

lemma Adapted.fills {T : End K V} (h : Adapted b (LinearMap.range T) s) :
    proj s * LinearMap.toMatrix b b T = LinearMap.toMatrix b b T ∧
      ∃ D, (LinearMap.toMatrix b b T) * D = proj s := by
  obtain ⟨g, hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  let f := (cut b s).codRestrict _ (h.cut_mem)
  have hf : T.comp (g.comp f) = cut b s := by
    ext x
    exact congrArg Subtype.val (DFunLike.congr_fun hg (f x))
  rw [← cut_matrix (b := b), ← LinearMap.toMatrix_comp]
  refine ⟨?_, LinearMap.toMatrix b b (g.comp f), by rw [← LinearMap.toMatrix_comp, hf]⟩
  exact congrArg _ (LinearMap.ext (fun x => h.fixed ⟨x, rfl⟩))

variable {Y : Type} [AddCommGroup Y] [Module K Y]

/-- Quotient by a coordinate subspace. -/
structure Display (b : Basis ι K V) (π : V →ₗ[K] Y) (co : Finset ι) : Prop where
  onto : Function.Surjective π
  ker : Adapted b π.ker coᶜ

variable {π : V →ₗ[K] Y} {co : Finset ι}

namespace Display

lemma cut_eq (h : Display b π co) (x y) :
    cut b co x = cut b co y ↔ π x = π y := by
  rw [← sub_eq_zero, ← map_sub, ← sub_eq_zero (a := π x), ← map_sub,
    ← LinearMap.mem_ker (f := π), h.ker]
  generalize x - y = z
  simp only [Finset.mem_compl, not_not]
  refine ⟨fun he i hi => ?_, fun he => ?_⟩
  · rw [← ite_eq_left (α := K) (t := b.coord i z) (e := 0) hi, ← coord_cut, he, map_zero]
  · apply b.equivFun.injective
    funext i
    change b.coord i _ = b.coord i _
    rw [coord_cut, map_zero]
    split
    · exact he i ‹_›
    · rfl

lemma read (h : Display b π co) (x) : π (cut b co x) = π x := by
  rw [← h.cut_eq]
  apply b.equivFun.injective
  funext i
  change b.coord i _ = b.coord i _
  rw [coord_cut, coord_cut]
  split <;> rfl

lemma proj_zero (h : Display b π co) {N : End K V} (hN : ∀ x, π (N x) = 0) :
    proj co * LinearMap.toMatrix b b N = 0 := by
  rw [← cut_matrix (b := b), ← LinearMap.toMatrix_comp, map_eq_zero_iff _ (LinearEquiv.injective _)]
  ext x
  change cut b co (N x) = 0
  rw [← map_zero (cut b co), h.cut_eq, hN, map_zero]

lemma proj_stable (h : Display b π co) {F : End K V} {L : End K Y}
    (hF : ∀ x, π (F x) = L (π x)) :
    proj co * LinearMap.toMatrix b b F * proj co = proj co * LinearMap.toMatrix b b F := by
  rw [← cut_matrix (b := b), ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  exact congrArg _ (LinearMap.ext (fun x =>
    (h.cut_eq (F (cut b co x)) (F x)).mpr (by rw [hF, hF, read h])))

variable (h : Display b π co) {T : End K V} {R : End K Y}

include h

lemma image (hT : ∀ x, π (T x) = R (π x)) (x) :
    x ∈ LinearMap.range ((cut b co).comp T) ↔
      π x ∈ LinearMap.range R ∧ ∀ i ∉ co, b.coord i x = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [LinearMap.comp_apply, h.read, hT]
    exact ⟨⟨_, rfl⟩, fun i hi => by rw [coord_cut, ite_eq_right hi]⟩
  rintro ⟨⟨y, hy⟩, hx⟩
  obtain ⟨u, rfl⟩ := h.onto y
  refine ⟨u, ?_⟩
  rw [← hT, ← h.cut_eq] at hy
  rw [LinearMap.comp_apply, hy]
  apply b.equivFun.injective
  funext i
  change b.coord i _ = b.coord i _
  rw [coord_cut]; split
  · rfl
  · exact (hx i ‹_›).symm

lemma adapted (hT : ∀ x, π (T x) = R (π x))
    (hs : Adapted b (Submodule.comap π (LinearMap.range R)) s) :
    Adapted b (LinearMap.range ((cut b co).comp T)) (s ∩ co) := by
  intro x
  rw [image h hT, ← Submodule.mem_comap, hs]
  simp only [Finset.mem_inter]
  grind

lemma rank (hT : ∀ x, π (T x) = R (π x))
    (hs : Adapted b (Submodule.comap π (LinearMap.range R)) s) :
    finrank K (LinearMap.range R) = (s ∩ co).card := by
  rw [← (h.adapted hT hs).finrank]
  let U := LinearMap.range ((cut b co).comp T)
  let f : U →ₗ[K] LinearMap.range R :=
    (π.comp U.subtype).codRestrict _ (fun x => ((h.image hT _).mp x.2).1)
  refine (LinearEquiv.ofBijective f ⟨?_, ?_⟩).symm.finrank_eq
  · rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩ he
    apply Subtype.ext
    have hm := congrArg Subtype.val he
    change π (cut _ _ _) = π (cut _ _ _) at hm
    rw [read h, read h, ← h.cut_eq] at hm
    exact hm
  · rintro ⟨_, u, rfl⟩
    obtain ⟨x, rfl⟩ := h.onto u
    exact ⟨⟨_, x, rfl⟩, Subtype.ext ((h.read _).trans (hT x))⟩

lemma finrank_eq : finrank K Y = co.card := by
  have hs : Adapted b (Submodule.comap π (LinearMap.range LinearMap.id)) Finset.univ := by
    intro x; simp
  have he : finrank K (LinearMap.range (LinearMap.id : End K Y)) = (Finset.univ ∩ co).card :=
    h.rank (T := LinearMap.id) (fun _ => rfl) hs
  rw [LinearMap.range_id, finrank_top, Finset.univ_inter] at he
  exact he

end Display

private lemma descend_prod {L : Type} [Field L] (j : L →+* K)
    (A B : Matrix ι ι L) (h : ∃ D, j.mapMatrix A * D = j.mapMatrix B) :
    ∃ D, A * D = B := by
  let : Algebra L K := j.toAlgebra
  obtain ⟨f, hf⟩ := (Algebra.linearMap L K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr j.injective)
  obtain ⟨D, hD⟩ := h
  refine ⟨D.map f, ?_⟩
  ext i k
  have he : ∑ u, A i u • D u k = j (B i k) := by
    simp only [Algebra.smul_def]
    exact congrArg (fun M => M i k) hD
  have := congrArg f he
  rw [map_sum, show f (j (B i k)) = _ from DFunLike.congr_fun hf _] at this
  simp only [map_smul] at this
  exact this

lemma fills_of_matrix {E G : Type} [Field E] [NumberField E] [Group G] [TopologicalSpace G]
    {d : ℕ} (S : Sheet E G d) (j : S.K →+* K)
    {M : BoxMat d S.O} {b : Basis (Fin d) K V} {T : End K V} {s : Finset (Fin d)}
    (e : (j.comp S.ι).mapMatrix M = LinearMap.toMatrix b b T)
    (h : Adapted b (LinearMap.range T) s) :
    S.Fills M s := by
  refine ⟨?_, descend_prod j _ _ ?_⟩
  · have hi : Function.Injective ((j.comp S.ι).mapMatrix : BoxMat d _ →+* _) :=
      Matrix.map_injective (j.injective.comp Subtype.val_injective)
    apply hi
    rw [map_mul, e, mapMatrix_proj]
    exact h.fills.1
  · rw [mapMatrix_proj]
    change ∃ D, (j.comp S.ι).mapMatrix M * D = _
    rw [e]
    exact h.fills.2

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
