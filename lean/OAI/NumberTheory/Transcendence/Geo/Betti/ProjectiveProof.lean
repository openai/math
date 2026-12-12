module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Projective
public import OAI.NumberTheory.Transcendence.Geo.Betti.PDContract
import OAI.NumberTheory.Transcendence.Geo.Along.An
import OAI.NumberTheory.Transcendence.Geo.Proj.RelHyperplane
import OAI.NumberTheory.Transcendence.Geo.An.AffSpace
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-! # Projective ranks via Poincaré duality -/

open AlgebraicGeometry AlgebraicGeometry.PSpace

namespace OAI.NumberTheory.Transcendence.Betti.ProjectiveRanks

variable {S : Scheme.{0}} {ι : Type} [Finite ι]

private def Dim (M : Type) [AddCommGroup M] [Module ℚ M] (d : ℕ) : Prop :=
  Module.Finite ℚ M ∧ Module.finrank ℚ M = d

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℚ M] [Module ℚ N]

private lemma Dim.zero [Subsingleton M] : Dim M 0 :=
  ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩

private lemma Dim.subsingleton (h : Dim M 0) : Subsingleton M := by
  have := h.1
  exact Module.finrank_zero_iff.mp h.2

private lemma Dim.congr {d : ℕ} (h : Dim M d) (e : M ≃ₗ[ℚ] N) : Dim N d := by
  have := h.1
  exact ⟨Module.Finite.equiv e, e.finrank_eq.symm.trans h.2⟩

private abbrev omitIndex (a : ι) : {b // b ≠ a} ↪ ι := .subtype _

private lemma hyperField (pd : PDContract) {K : Type} [Field K] (s : K →+* ℂ)
    (a : ι) (i : ℤ) :
    Dim (relCohom ℚ ((relEmb (Sp K) (omitIndex a)).an (Sp.pt s)) i)
      (if i = 2 * Nat.card {b // b ≠ a} then 1 else 0) :=
  pd s _ (relChartIncl (Sp K) a) _
    { closed := isClosedImmersion_relEmb _ _
      openImm := inferInstance
      range := rel_hyperplane _ _
      proper := inferInstance
      smooth := inferInstance
      dim := fun x => (AffineSpace.chart x).rdim }
    (SFT.contractibleSpace_affSpace _ _) i

private lemma hyper (pd : PDContract) (s : S.pt ℂ) (a : ι) (i : ℤ) :
    Dim (relCohom ℚ ((relEmb S (omitIndex a)).an s) i)
      (if i = 2 * Nat.card {b // b ≠ a} then 1 else 0) := by
  have e : s.hom.pt (Sp.pt (RingHom.id ℂ)) = s := by
    exact s.map_id
  let f := (relCart ι s.hom).ptHomeo e
  let g := (relCart {b // b ≠ a} s.hom).ptHomeo e
  let u := (relEmb (Sp ℂ) (omitIndex a)).an (Sp.pt (RingHom.id ℂ))
  let v := (relEmb S (omitIndex a)).an s
  have w : ContinuousMap.comp f u = v.comp g :=
    ContinuousMap.ext fun x => Subtype.ext (by
      have hh := congrArg Subtype.val ((relCart_comm_relEmb s.hom (omitIndex a)).pt x)
      exact hh)
  exact (hyperField pd (RingHom.id ℂ) a i).congr (LinearEquiv.ofBijective _
    (relPullH_bijective ℚ u v f g w
      (pullH_bijective _ _ f.isHomeomorph) (pullH_bijective _ _ g.isHomeomorph) i)).symm

private def size (n : ℕ) (i : ℤ) : ℕ :=
  if 0 ≤ i ∧ Even i ∧ i < 2 * n then 1 else 0

private lemma step {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (u : C(Y, X))
    (d : ℕ)
    (h : ∀ i : ℤ, Dim (relCohom ℚ u i) (if i = 2 * d then 1 else 0))
    (hy : ∀ i, Dim (cohom ℚ Y i) (size d i)) (i : ℤ) :
    Dim (cohom ℚ X i) (size (d+1) i) ∧ Function.Surjective (pullH ℚ u i) := by
  have low (j : ℤ) (hj : 2 * d - 1 ≤ j) : Subsingleton (cohom ℚ Y j) := by
    specialize hy j
    have hz : size d j = 0 := by unfold size; rw [ite_eq_right]; simp only [Int.even_iff]; omega
    rw [hz] at hy
    exact hy.subsingleton
  have away (j : ℤ) (hj : j ≠ 2 * d) : Subsingleton (relCohom ℚ u j) := by
    specialize h j
    rw [ite_eq_right hj] at h
    exact h.subsingleton
  have les := Cx.fiber.les (pull ℚ u)
  have surj : Function.Surjective (pullH ℚ u i) := by
    by_cases e : i + 1 = 2 * d
    · exact fun x => ⟨0, (low i (by omega)).elim ..⟩
    · exact Cx.surj_of_exact_zero (les.right rfl) (away _ e)
  refine ⟨?_, surj⟩
  by_cases e : i = 2 * d
  · have bij : Function.Bijective (πH ℚ u i) :=
      ⟨Cx.inj_of_exact_zero (les.left (sub_add_cancel i 1)) (low _ (by omega)),
        Cx.surj_of_exact_zero (les.mid i) (low _ (by omega))⟩
    have hz : size (d+1) i = 1 := by unfold size; rw [ite_eq_left]; simp only [Int.even_iff]; omega
    rw [hz]
    specialize h i
    rw [ite_eq_left e] at h
    exact h.congr (LinearEquiv.ofBijective _ bij)
  · have bij : Function.Bijective (pullH ℚ u i) :=
      ⟨Cx.inj_of_exact_zero (les.mid i) (away _ e), surj⟩
    have hz : size (d+1) i = size d i := by
      unfold size
      simp only [Int.even_iff]
      split_ifs <;> omega
    rw [hz]
    exact (hy i).congr (LinearEquiv.ofBijective _ bij).symm

private lemma card_omit (a : ι) : Nat.card ι = Nat.card {b // b ≠ a} + 1 := by
  classical
  have := Fintype.ofFinite ι
  have : Nonempty ι := ⟨a⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  simp [Nat.sub_add_cancel Fintype.card_pos]

variable (pd : PDContract) (s : S.pt ℂ)
include pd

private lemma dim (i : ℤ) : Dim (cohom ℚ ((rel ι S).pt s) i) (size (Nat.card ι) i) := by
  induction n : Nat.card ι using Nat.strong_induction_on generalizing ι i with
  | h n' ih =>
    rcases isEmpty_or_nonempty ι with he | ⟨⟨a⟩⟩
    · have : IsEmpty ((rel ι S).pt s) :=
        ⟨fun x => he.false (exists_inChart (relPt x)).choose⟩
      have : n' = 0 := n.symm.trans Nat.card_of_isEmpty
      rw [this, show size 0 i = 0 by unfold size; rw [ite_eq_right]; omega]
      exact Dim.zero
    rw [card_omit a] at n
    rw [← n]
    exact (step _ _ (hyper pd s a) (fun j => ih _ (by omega) j rfl) i).1

private lemma surjective {κ : Type} [Finite κ] (e : ι ↪ κ) (i : ℤ) :
    Function.Surjective (pullH ℚ ((relEmb S e).an s) i) := by
  induction n : Nat.card κ using Nat.strong_induction_on generalizing κ with
  | h n' ih =>
    by_cases he : Function.Surjective e
    · let g := (Equiv.ofBijective e ⟨e.injective, he⟩).symm.toEmbedding
      have hg : e.trans g = .refl _ := by
        ext z
        exact (Equiv.ofBijective e ⟨e.injective, he⟩).symm_apply_apply z
      intro x
      exact ⟨pullH ℚ ((relEmb S g).an s) i x, by
        rw [← pullH_comp_apply, ← SFT.comp_an, ← relEmb_trans, hg, relEmb_refl, SFT.id_an,
          pullH_id]; rfl⟩
    unfold Function.Surjective at he
    push Not at he
    obtain ⟨a, ha⟩ := he
    rw [card_omit a] at n
    let g : ι ↪ {b // b ≠ a} := ⟨fun z => ⟨e z, ha z⟩,
      fun _ _ h => e.injective (congrArg Subtype.val h)⟩
    rw [show e = g.trans (omitIndex a) from rfl, relEmb_trans, SFT.comp_an, pullH_comp]
    exact (ih _ (by omega) g rfl).comp (step _ _ (hyper pd s a) (dim pd s) i).2

public theorem assemblyStep : ProjectiveRanks :=
  fun s => ⟨fun _ _ i => (dim pd s i).1, fun _ _ i => (dim pd s i).2,
    fun e i => surjective pd s e i⟩

end OAI.NumberTheory.Transcendence.Betti.ProjectiveRanks
