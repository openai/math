module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Tests
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage
import OAI.NumberTheory.Transcendence.Curves.DG.Cone

/-!
# Locality for cell tests

* Cell homotopies induce equality on cohomology.
* Thick extension of tests.
* Criteria for rationalization, excision and Galois tests.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence

universe u

namespace Cell
open Cx

variable {C : Type*} [Category* C] {A B : Cell C} (P : Cᵒᵖ ⥤ Cx.{u})

lemma Homotopic.pull_H {f g : A ⟶ B} (h : Homotopic f g) (i : ℤ) :
    (pull P f).H i = (pull P g).H i := by
  obtain ⟨k,hk⟩ := (homotopic_zero_iff _).mp (Homotopic.sub_zero_iff.mpr h)
  have z : ((cone (𝟙 A)).coh P).Acyclic := by
    rw [← qiso_pull_iff, pull_id]
    exact iso_qiso (Iso.refl _)
  have := z i
  rw [← sub_eq_zero, ← sub_H, ← pull_sub, ← hk, pull_comp, comp_H]
  ext x
  rw [AddMonoidHom.comp_apply, Subsingleton.elim ((pull P k).H i x) 0, map_zero]
  rfl

lemma Thick.acyclic {G : Cell C → Prop} (test : ∀ A, G A → (A.coh P).Acyclic)
    (h : Thick G A) : (A.coh P).Acyclic := by
  induction h with
  | of h => exact test _ h
  | empty => exact Cell.acyclic _ (fun i => Empty.elim i)
  | retract j p hj _ ih =>
    intro i
    have := ih i
    have h := hj.pull_H P i
    rw [pull_comp, comp_H, pull_id, id_H] at h
    constructor
    intro x y
    rw [← AddMonoidHom.id_apply _ x, ← AddMonoidHom.id_apply _ y, ← h,
      AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    exact congrArg _ (Subsingleton.elim ..)
  | @shift A n _ ih =>
    intro i
    have := ih (i-n)
    exact (A.HShift P (show n + (i-n) = i by omega)).injective.subsingleton
  | cone f _ _ ia ib =>
    rw [← qiso_pull_iff]
    intro i
    have := ia i
    have := ib i
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩

lemma acyclic_single_iff (X : C) :
    ((single X).coh P).Acyclic ↔ (P.obj (op X)).Acyclic :=
  (iso_qiso (cohSingleIso P X)).acyclic_iff

lemma acyclic_pair_iff {X Y : C} (f : Y ⟶ X) :
    ((pair f).coh P).Acyclic ↔ (P.map f.op).Qiso :=
  (iso_qiso (cohPairIso P f)).acyclic_iff.trans fiber.acyclic_iff

lemma qiso_pull_pairMap_iff {X Y U V : C}
    (f : V ⟶ Y) (g : U ⟶ X) (a : V ⟶ U) (b : Y ⟶ X) (w : a ≫ g = f ≫ b) :
    (pull P (pairMap f g a b w)).Qiso ↔
      IsCart (P.map g.op) (P.map b.op) (P.map a.op) (P.map f.op) := by
  rw [qiso_iff_square (cohPairIso_naturality P f g a b w).symm (iso_qiso _) (iso_qiso _)]
  refine ⟨fun h => ⟨?_,h⟩, fun h => h.qiso⟩
  change P.map g.op ≫ P.map a.op = P.map b.op ≫ P.map f.op
  rw [← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp, w]

end Cell

namespace Cx

/-- Rational cohomology groups. -/
def HasRatH (X : Cx) : Prop :=
  ∀ (n : ℕ), n ≠ 0 → ∀ i, Function.Bijective (fun x : X.H i => n • x)

lemma Hom.H_nsmul_apply {X : Cx} {Y : Cx} (n : ℕ) (f : X ⟶ₖ Y) (i) (x) :
    (n • f).H i x = n • (f.H i x) := by
  rw [← HAdd_apply, map_nsmul]
  simp

lemma id_H_nsmul_apply (X : Cx) (n : ℕ) (i) (x) :
    (n • 𝟙 X).H i x = n • x :=
  (Hom.H_nsmul_apply _ (𝟙 X) _ _).trans (by simp)

lemma hasRatH_of_module (K : Type*) [Field K] [CharZero K]
    (X : Cx) [∀ i, Module K (X.H i)] : X.HasRatH := by
  intro n hn i
  have h : (n : K) ≠ 0 := by exact_mod_cast hn
  simp only [← Nat.cast_smul_eq_nsmul K]
  exact ⟨Function.LeftInverse.injective (fun x => inv_smul_smul₀ h x), fun x => ⟨_, smul_inv_smul₀ h x⟩⟩

lemma hasRatH_iff (X : Cx) :
    X.HasRatH ↔ ∀ (n : ℕ), n ≠ 0 → (n • 𝟙 X).Qiso := by
  unfold HasRatH Hom.Qiso
  simp only [show ∀ n i, ⇑((n • 𝟙 X).H i) = _ from fun n i =>
    funext (id_H_nsmul_apply X n i)]

end Cx

namespace Cell
open Cx

variable {C : Type*} [Category* C] (P : Cᵒᵖ ⥤ Cx.{u})

lemma hasRatH_coh (A : Cell C) (h : ∀ i, (P.obj (op (A.X i))).HasRatH) :
    (A.coh P).HasRatH := by
  refine (hasRatH_iff _).mpr fun n hn => ?_
  let a : NatX P P :=
    ⟨fun X => n • 𝟙 (P.obj X), fun f => by
      change _ ≫ P.map f = P.map f ≫ _
      simp [Preadditive.nsmul_comp, Preadditive.comp_nsmul]⟩
  convert A.qiso_cohNat (f := a) (fun i => (hasRatH_iff _).mp (h i) n hn) using 1
  ext
  simp [a]

lemma acyclic_cone_nsmul_id (A : Cell C)
    (h : ∀ i, (P.obj (op (A.X i))).HasRatH)
    (n : ℕ) (hn : n ≠ 0) :
    ((cone (n • 𝟙 A)).coh P).Acyclic := by
  rw [← qiso_pull_iff, pull_nsmul, pull_id]
  exact (hasRatH_iff _).mp (hasRatH_coh P A h) n hn

end Cell

namespace Cx

lemma isCart_mod_image {X : Cx} {Y : Cx}
    (f : X ⟶ₖ Y) (a : X ⟶ₖ X) (b : Y ⟶ₖ Y) (w : b.comp f = f.comp a)
    (hx : X.HasRatH) (hy : Y.HasRatH)
    (hi : ∀ i, Function.Injective (f.H i))
    (n : ℕ) (hn : n ≠ 0)
    (h : ∀ i y, n • y - b.H i y ∈ Set.range (f.H i)) : IsCart f a b f := by
  refine ⟨w, fun i => ?_⟩
  have hs : Function.Surjective (fiber.δ f (sub_add_cancel i 1)) :=
    fun x => ((fiber.les f).left (sub_add_cancel i 1) x).mp (hi i (by
      rw [map_zero]
      exact ((fiber.les f).mid i _).mpr ⟨x,rfl⟩))
  have act y :
      (fiber.map _ _ w.symm).H i (fiber.δ f (sub_add_cancel i 1) y) =
        fiber.δ f (sub_add_cancel i 1) (n • y) := by
    rw [← fiber.naturality, eq_comm, ← sub_eq_zero, ← map_sub]
    exact ((fiber.les f).right (sub_add_cancel i 1) _).mpr (h _ _)
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    rintro z hz
    obtain ⟨y,rfl⟩ := hs z
    rw [act] at hz
    obtain ⟨x,hx'⟩ := ((fiber.les f).right _ _).mp hz
    obtain ⟨x',rfl⟩ := (hx n hn _).2 x
    exact ((fiber.les f).right _ _).mpr
      ⟨x', (hy n hn _).1 ((map_nsmul ..).symm.trans hx')⟩
  · intro z
    obtain ⟨y,rfl⟩ := hs z
    obtain ⟨y',rfl⟩ := (hy n hn _).2 y
    exact ⟨_, act y'⟩

end Cx

namespace Cell
open Cx

variable {C : Type*} [Category* C] (P : Cᵒᵖ ⥤ Cx.{u})
    {X Y : C} (p : Y ⟶ X) {I : Type*} [Fintype I] (σ : I → (Y ⟶ Y))

/-- Cohomological criterion for the Galois test:
injective pullback, with the norm image lifting. -/
def GalExact : Prop :=
  ∀ i, Function.Injective ((P.map p.op).H i) ∧
    ∀ y, ∃ x, (P.map p.op).H i x = ∑ j, (P.map (σ j).op).H i y

lemma galExact_of_invariants
    (perm : ∀ i, ∃ e : Equiv.Perm I, ∀ j, σ i ≫ σ j = σ (e j))
    (inj : ∀ i, Function.Injective ((P.map p.op).H i))
    (surj : ∀ i y, (∀ j, (P.map (σ j).op).H i y = y) →
      ∃ x, (P.map p.op).H i x = y) :
    GalExact P p σ := by
  intro i
  refine ⟨inj i, fun y => surj i _ fun j => ?_⟩
  obtain ⟨e,h⟩ := perm j
  rw [map_sum]
  refine Fintype.sum_equiv e _ _ fun a => ?_
  rw [← AddMonoidHom.comp_apply, ← comp_H, ← P.map_comp, ← op_comp, h]

lemma cohSingle_H (i) (y : ((single Y).coh P).H i)
    (f : X ⟶ Y) :
    (cohSingleIso P X).hom.H i ((pull P (singleMap f)).H i y) =
      (P.map f.op).H i ((cohSingleIso P Y).hom.H i y) := by
  rw [← AddMonoidHom.comp_apply, ← comp_H, cohSingleIso_naturality, comp_H,
    AddMonoidHom.comp_apply]

lemma qiso_pull_galMap [Nonempty I] (hp : ∀ j, σ j ≫ p = p)
    (hx : (P.obj (op X)).HasRatH) (hy : (P.obj (op Y)).HasRatH)
    (h : GalExact P p σ) :
    (pull P (galMap p σ hp)).Qiso := by
  unfold galMap
  rw [qiso_iff_square (cohConeIso_naturality ..).symm (iso_qiso _) (iso_qiso _)]
  refine (isCart_mod_image (pull P (singleMap p)) (pull P 0)
    (pull P (galDiff σ))
    (pull_square P _ _ _ _ (by rw [galDiff_p _ _ hp]; simp))
    (hasRatH_coh _ _ (fun _ => hx)) (hasRatH_coh _ _ (fun _ => hy))
    ?_ (Fintype.card I) (Fintype.card_pos.ne') ?_).flip.qiso
  · intro i x x' w
    apply (iso_qiso (cohSingleIso P X) i).1
    apply (h i).1
    rw [← cohSingle_H, ← cohSingle_H, w]
  · intro i y
    obtain ⟨x,w⟩ := (h i).2 ((cohSingleIso P Y).hom.H i y)
    obtain ⟨x,rfl⟩ := (iso_qiso (cohSingleIso P X) i).2 x
    refine ⟨x, ?_⟩
    rw [galDiff_eq, pull_sub, sub_H, AddMonoidHom.sub_apply, pull_nsmul,
      pull_id, id_H_nsmul_apply, sub_sub_cancel, pull_sum_H_apply]
    apply (iso_qiso (cohSingleIso P Y) i).1
    rw [cohSingle_H, w, map_sum]
    exact Finset.sum_congr rfl fun j _ => (cohSingle_H ..).symm

end Cell
end OAI.NumberTheory.Transcendence
