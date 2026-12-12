module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.LoopOrder
public import OAI.NumberTheory.Transcendence.Geo.Betti.RelPath
public import OAI.NumberTheory.Transcendence.Geo.Betti.UCT
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Injective

/-!
# Loop classes in homology

Hurewicz in degree one. Builds on the earlier
`OAI.NumberTheory.Transcendence.Geo.Betti.Path` (cohomology gives **all** additive
characters of π₁), with edge-chain and universal coefficient APIs
also from there. Thus it's mostly universal properties.

Path classes throughout are up to homotopy fixing endpoints.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals

open Betti
open Curves (πpath)
open Path.Homotopic.Quotient

variable (R : Type) [CommRing R] {A X Y : Type}
  [AddCommGroup A] [Module R A]
  [TopologicalSpace X] [TopologicalSpace Y]
  {x x' : X}

open CategoryTheory in
private lemma inj_ext {b c : A}
    (h : ∀ (I : Type) [AddCommGroup I] [Module R I] [Module.Injective R I]
      (i : A →ₗ[R] I), i b = i c) :
    b = c := by
  let j := Injective.ι (ModuleCat.of R A)
  have hm := (ModuleCat.mono_iff_injective j).mp inferInstance
  let I := Injective.under (ModuleCat.of R A)
  have : Module.Injective R I :=
    @Module.injective_module_of_injective_object _ _ _ _ _ (inferInstanceAs (Injective I))
  exact hm (h I j.hom)

local notation "eval" => Frame.evalH (frame X) R (add_neg_cancel 1)

lemma homology1_ext {b c : homology R X 1}
    (h : ∀ (A : Type) [AddCommGroup A] [Module R A] (a : cohom A X 1), eval a b = eval a c) :
    b = c := by
  apply inj_ext R
  intro I _ _ _ i
  obtain ⟨a, rfl⟩ := (frame X).evalH_surjective_of_injective R (add_neg_cancel 1) i
  exact h I a

private lemma evalHur (a : cohom A X 1) (p : Path x x) :
    eval a ((frame X).cycleClass (add_neg_cancel 1) (edgeChain p 1)) = loopValue p a := by
  rw [Frame.evalH_def, Frame.pairH_cycleClass _ _ _ _ (isCycle_edgeChain ..),
    cycleEval_edgeChain]
  exact one_smul R _

/-- The singular homology class of a loop. -/
def hur (p : πpath x x) : homology R X 1 :=
  (frame X).cycleClass (add_neg_cancel 1) (edgeChain p.out 1)

lemma evalH_hur (a : cohom A X 1) (p : πpath x x) :
    eval a (hur R p) = character x a (Additive.ofMul (FundamentalGroup.fromPath p)) := by
  rw [hur, evalHur, ← character_class]
  have e : mk p.out = p := Quotient.out_eq _
  change character x a (Additive.ofMul (FundamentalGroup.fromPath (mk p.out))) = _
  rw [e]

lemma evalH_hur_mk (a : cohom A X 1) (p : Path x x) :
    eval a (hur R (mk p)) = loopValue p a :=
  (evalH_hur ..).trans (character_class ..)

lemma hur_mk (p : Path x x) :
    hur R (mk p) = (frame X).cycleClass (add_neg_cancel 1) (edgeChain p 1) :=
  homology1_ext R fun _ _ _ _ => (evalH_hur_mk ..).trans (evalHur ..).symm

@[simp] lemma hur_refl (x : X) : hur R (refl x) = 0 := by
  apply homology1_ext R
  intro A _ _ a
  rw [evalH_hur, map_zero]
  exact map_zero _

@[simp] lemma hur_trans (p q : πpath x x) :
    hur R (p.trans q) = hur R p + hur R q := by
  apply homology1_ext R
  intro A _ _ a
  rw [map_add, add_comm, evalH_hur, evalH_hur, evalH_hur]
  exact map_add _ _ _

@[simp] lemma hur_symm (p : πpath x x) : hur R p.symm = -hur R p := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hur_trans, symm_trans, hur_refl]

lemma hur_conj (p : πpath x x') (q : πpath x' x') :
    hur R (p.trans (q.trans p.symm)) = hur R q := by
  induction p with | mk p =>
  induction q with | mk q =>
  apply homology1_ext R
  intro A _ _ a
  rw [← trans_assoc, ← mk_symm, ← mk_trans, ← mk_trans, evalH_hur_mk, evalH_hur_mk]
  rw [loopValue_conj]

@[simp] lemma hur_cast (p : πpath x x) (h : x' = x) :
    hur R (p.cast h h) = hur R p := by subst x'; simp

/-- Hurewicz, chronological. -/
def Loop.class (x : X) : Loop x →* Multiplicative (homology R X 1) where
  toFun p := Multiplicative.ofAdd (hur R p.path)
  map_one' := congrArg Multiplicative.ofAdd (hur_refl ..)
  map_mul' _ _ := congrArg Multiplicative.ofAdd (hur_trans ..)

@[simp] lemma Loop.class_apply (p : Loop x) :
    Loop.class R x p = Multiplicative.ofAdd (hur R p.path) := rfl

lemma chainMap_hur (f : C(X,Y)) (p : πpath x x) :
    ((Frame.Hom.chainMap (frameMap f) R).H (-1)) (hur R p) = hur R (p.map f) := by
  induction p with | mk p =>
  rw [hur_mk, Frame.Hom.chainMap_cycleClass _ _ (isCycle_edgeChain ..), push_edgeChain,
    ← hur_mk, mk_map]

lemma chainPost_hur {S : Type} [CommRing S] (σ : R →+* S) (p : πpath x x) :
    ((frame X).chainPost σ.toAddMonoidHom).H (-1) (hur R p) = hur S p := by
  induction p with | mk p =>
  rw [hur_mk, hur_mk, Frame.chainPost_cycleClass _ _ _ (isCycle_edgeChain ..)]
  simp [edgeChain, Frame.coeff]

variable [PathConnectedSpace X]

lemma homology1_lhom_ext (x : X)
    {f g : homology R X 1 →ₗ[R] A}
    (h : ∀ p : πpath x x, f (hur R p) = g (hur R p)) :
    f = g := by
  refine LinearMap.ext fun b => inj_ext R ?_
  intro I _ _ _ i
  obtain ⟨a, ha⟩ := (frame X).evalH_surjective_of_injective R (add_neg_cancel 1) (i.comp f)
  obtain ⟨a', ha'⟩ := (frame X).evalH_surjective_of_injective R (add_neg_cancel 1) (i.comp g)
  have : a = a' := character_bijective (x := x) |>.1 <| AddMonoidHom.ext fun p => by
    change character x a (Additive.ofMul (FundamentalGroup.fromPath p.toMul.toPath)) =
      character x a' (Additive.ofMul (FundamentalGroup.fromPath p.toMul.toPath))
    rw [← evalH_hur R, ← evalH_hur R, ha, ha']
    exact congrArg i (h _)
  subst a'; exact DFunLike.congr_fun (ha.symm.trans ha') b

lemma hur_span (x : X) :
    Submodule.span R (Set.range (hur R (x := x))) = ⊤ := by
  let S := Submodule.span R (Set.range (hur R (x := x)))
  have h : S.mkQ = 0 := homology1_lhom_ext R x fun p => by
    have : hur R p ∈ S := Submodule.subset_span (Set.mem_range_self _)
    exact (Submodule.Quotient.mk_eq_zero S).mpr this
  change S = ⊤
  rw [← Submodule.ker_mkQ S, h, LinearMap.ker_zero]

/-- Universal property, chronological: extend an additive character. -/
lemma hur_lift (f : πpath x x → A) (h : ∀ p q, f (p.trans q) = f p + f q) :
    ∃ l : homology R X 1 →ₗ[R] A, ∀ p, l (hur R p) = f p := by
  let a : Additive (FundamentalGroup X x) →+ A := AddMonoidHom.mk' (fun p => f p.toMul.toPath)
    (fun p q => (h q.toMul.toPath p.toMul.toPath).trans (add_comm ..))
  obtain ⟨b, hb⟩ := character_bijective.2 a
  exact ⟨eval b, fun p => (evalH_hur ..).trans (DFunLike.congr_fun hb _)⟩

lemma evalH1_bijective :
    Function.Bijective ((frame X).evalH R (A := A) (add_neg_cancel 1)) := by
  let x : X := Classical.arbitrary _
  constructor
  · intro a b h
    refine character_bijective (x := x) |>.1 <| AddMonoidHom.ext fun p => ?_
    change character x a (Additive.ofMul (FundamentalGroup.fromPath p.toMul.toPath)) =
      character x b (Additive.ofMul (FundamentalGroup.fromPath p.toMul.toPath))
    rw [← evalH_hur R, ← evalH_hur R, h]
  intro f
  let c := AddMonoidHom.mk' (fun p : Additive (FundamentalGroup X x) =>
    f (hur R p.toMul.toPath)) (fun p q => by
      change f (hur R (q.toMul.toPath.trans p.toMul.toPath)) = _
      rw [hur_trans, map_add, add_comm])
  obtain ⟨a, ha⟩ := character_bijective.2 c
  exact ⟨a, homology1_lhom_ext R x fun _ =>
    (evalH_hur ..).trans (DFunLike.congr_fun ha _)⟩

private lemma classify {G : Type} [Group G] (e : G ≃ πpath x x)
    (he : ∀ p q, e (p*q) = (e p).trans (e q)) :
    Function.Surjective (hur ℤ (x := x)) ∧
    ∀ p, hur ℤ (e p) = 0 ↔ p ∈ commutator G := by
  let h := AddMonoidHom.mk' (fun p : Additive G => hur ℤ (e p.toMul)) fun p q => by
    change hur ℤ (e (p.toMul * q.toMul)) = _
    rw [he, hur_trans]
  constructor
  · have hr : h.range = ⊤ := by
      apply top_unique
      change (⊤ : Submodule ℤ _) ≤ h.range.toIntSubmodule
      erw [← hur_span ℤ x, Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      obtain ⟨q,rfl⟩ := e.surjective p
      exact ⟨Additive.ofMul q, rfl⟩
    intro b
    have : b ∈ h.range := hr ▸ AddSubgroup.mem_top b
    exact ⟨_, this.choose_spec⟩
  intro p
  obtain ⟨l, hl⟩ := hur_lift ℤ (fun q => Additive.ofMul (Abelianization.of (e.symm q))) (by
    intro p q
    obtain ⟨p, rfl⟩ := e.surjective p
    obtain ⟨q, rfl⟩ := e.surjective q
    rw [← he]; simp)
  constructor
  · intro hp
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    specialize hl (e p)
    rw [hp, map_zero, Equiv.symm_apply_apply] at hl
    exact congrArg Additive.toMul hl.symm
  · intro hp
    let h' : G →* Multiplicative (homology ℤ X 1) :=
      MonoidHom.mk' (fun g => Multiplicative.ofAdd (h (Additive.ofMul g)))
        (fun p q => congrArg Multiplicative.ofAdd (map_add h _ _))
    exact congrArg Multiplicative.toAdd
      (MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker h' hp))

lemma hur_surjective : Function.Surjective (hur ℤ (x := x)) :=
  (classify (Equiv.ofBijective _ Loop.path_bijective) fun _ _ => rfl).1

lemma hur_eq_zero_loop (p : Loop x) :
    hur ℤ p.path = 0 ↔ p ∈ commutator (Loop x) :=
  (classify (Equiv.ofBijective _ Loop.path_bijective) fun _ _ => rfl).2 p

lemma hur_eq_zero_fundamental (p : FundamentalGroup X x) :
    hur ℤ p.toPath = 0 ↔ p ∈ commutator (FundamentalGroup X x) := by
  let e := Loop.reverse.symm.toEquiv.trans
    (Equiv.ofBijective _ (Loop.path_bijective (x := x)))
  rw [← (classify e (by
    intro p q
    change Loop.path (Loop.reverse.symm (p*q)) = _
    rw [map_mul]; rfl)).2 p]
  change _ ↔ hur ℤ p.toPath.symm = 0
  rw [hur_symm, neg_eq_zero]

open scoped TensorProduct in
lemma homology1_baseChange_bijective (S : Type) [CommRing S] [Algebra R S]
    (L : S ⊗[R] homology R X 1 →ₗ[S] homology S X 1)
    (hL : ∀ p : πpath x x, L (1 ⊗ₜ[R] hur R p) = hur S p) :
    Function.Bijective L := by
  obtain ⟨l, hl⟩ := hur_lift S (fun p : πpath x x => (1 : S) ⊗ₜ[R] hur R p)
    (by simp [TensorProduct.tmul_add])
  have h₁ : L ∘ₗ l = .id := homology1_lhom_ext S x fun p => by
    rw [LinearMap.comp_apply, hl, hL, LinearMap.id_apply]
  have h₂ : l ∘ₗ L = .id := by
    ext w
    refine DFunLike.congr_fun (homology1_lhom_ext R x fun p => ?_) w
    change l (L (1 ⊗ₜ[R] hur R p)) = 1 ⊗ₜ[R] hur R p
    rw [hL, hl]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨l, DFunLike.congr_fun h₂, DFunLike.congr_fun h₁⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals
