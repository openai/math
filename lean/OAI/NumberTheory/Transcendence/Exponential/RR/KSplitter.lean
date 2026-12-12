module

public import OAI.NumberTheory.Transcendence.Exponential.RR.KStatement
import OAI.NumberTheory.Transcendence.Curves.Cover.Frame
import Mathlib.RingTheory.Smooth.Fiber

/-!
# The arithmetic splitting cover

We generate an arithmetic regular cover by all sheets over the geometric generic point.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.RR.K

open Curves

open Function Polynomial

variable {k : Type} [Field k] {L : Line k} {Y T : Cover L}

/-- The arithmetic closure properties we'll use. -/
structure Closure (Y T : Cover L) : Prop where
  domain : IsDomain T
  pos : 0 < T.deg
  split : Y.SplitBy T
  rich : Rich T 1
  gen : Algebra.adjoin L.R (⋃ f : Y →ₐ[L.R] T, Set.range f) = ⊤

section

variable {Ω : Type} [CommRing Ω] {ι : k →+* Ω} {z : Ω}

/-- Right action of decks. -/
abbrev turn (p : T.Fiber ι z) (g : Deck T) := Cover.pullFiber g.toAlgHom p

lemma Cohesive.ext [Nontrivial Ω] (h : Cohesive T) (p : T.Fiber ι z) :
    Injective (fun f : Y →ₐ[L.R] T => Cover.pullFiber f p) := by
  intro f g he
  have E (x) : p.val (f x) = p.val (g x) :=
    congrArg (fun q : Y.Fiber ι z => q.val x) he
  let F (f : Y →ₐ[L.R] T) : Sol (algebraMap L.R T) Y := ⟨f.toRingHom, f.commutes⟩
  have d := Y.dual Y.basis
  rcases h _ (d.idempotent (F f) (F g)) with H|H
  · have h' : (∑ i, f (Y.basis i) * g (Y.traceDual Y.basis i)) = 0 := H
    have h₁ := congrArg p.val h'
    have h₂ : (∑ i, g (Y.basis i) * g (Y.traceDual Y.basis i)) = 1 := d.dot_self (F g)
    have h₃ := congrArg p.val h₂
    simp only [map_sum, map_mul, map_zero, map_one, E] at h₁ h₃
    exact absurd (h₁.symm.trans h₃) zero_ne_one
  · exact DFunLike.ext _ _ fun x => by
      have := d.eq_mul (F f) (F g) x
      rw [H, one_mul, one_mul] at this
      exact this

lemma Cohesive.free [Nontrivial Ω] (h : Cohesive T) (p : T.Fiber ι z) :
    Injective (turn p) :=
  fun _ _ e => AlgEquiv.coe_toAlgHom_injective (h.ext p e)

end

lemma cohesive_of_domain [IsDomain T] : Cohesive T :=
  fun _ => IsIdempotentElem.iff_eq_zero_or_one.mp

lemma Closure.cohesive (h : Closure Y T) : Cohesive T := by
  have := h.domain
  exact cohesive_of_domain

section

variable {Ω : Type} [Field Ω] {ι : k →+* Ω} {z : Ω}

lemma Cohesive.finite (h : Cohesive T) (p : T.Fiber ι z) : Finite (Deck T) :=
  .of_injective _ (h.free p)

lemma Rich.card {r : ℕ} (h : Rich T r) [Finite (Deck T)] :
    T.deg ≤ r * Nat.card (Deck T) := by
  obtain ⟨I, i, f, hinj, le⟩ := h
  exact le.trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ hinj))

lemma Cohesive.deck_card (h : Cohesive T) (hr : Rich T 1) (p : T.Fiber ι z) :
    Nat.card (Deck T) = T.deg := by
  have := h.finite p
  refine le_antisymm ((Nat.card_le_card_of_injective _ (h.free p)).trans ?_)
    (by simpa using hr.card)
  rw [Nat.card_eq_fintype_card]
  exact T.card_fiber_le _ _

lemma Cohesive.transitive (h : Cohesive T) (hr : Rich T 1) (p : T.Fiber ι z) :
    Bijective (turn p) := by
  refine (h.free p).bijective_of_nat_card_le ?_
  rw [h.deck_card hr p, Nat.card_eq_fintype_card]
  exact T.card_fiber_le _ _

end

lemma cohesive_split (h : Cohesive T) {I : Type} [Finite I]
    (f : I → Y →ₐ[L.R] T) (hi : Injective f) (card : Nat.card I = Y.deg) :
    Y.SplitBy T := by
  have hs : Cover.Splits f := by
    intro Ω _ _ ι z p
    apply Injective.bijective_of_nat_card_le ((h.ext p).comp hi)
    rw [card, Nat.card_eq_fintype_card]
    exact Y.card_fiber_le _ _
  exact hs.splitBy ((Finite.equivFin I).trans (finCongr card))

lemma Cohesive.regular (h : Cohesive T) (hr : Rich T 1) (pos : T.deg ≠ 0) :
    T.Regular := by
  refine ⟨?_, pos⟩
  obtain ⟨I, i, f, hinj, le⟩ := hr
  let := Fintype.ofFinite I
  obtain ⟨e⟩ : Nonempty (Fin T.deg ↪ I) := Embedding.nonempty_of_card_le
    (by simpa [Nat.card_eq_fintype_card] using le)
  exact cohesive_split h (fun j => (f (e j)).toAlgHom)
    (AlgEquiv.coe_toAlgHom_injective.comp (hinj.comp e.injective)) (by simp)

lemma Closure.regular (h : Closure Y T) : T.Regular :=
  h.cohesive.regular h.rich h.pos.ne'

variable (Ω : Type) [Field Ω] [Algebra L.R Ω]

lemma finite_sol : Finite (Y →ₐ[L.R] Ω) := by
  have := Sol.finite (A := Y) (algebraMap L.R Ω)
  exact Finite.of_equiv _ Sol.equivAlgHom

lemma card_sol [IsAlgClosed Ω] : Nat.card (Y →ₐ[L.R] Ω) = Y.deg := by
  have := Sol.finite (A := Y) (algebraMap L.R Ω)
  let := Fintype.ofFinite (Sol (algebraMap L.R Ω) Y)
  rw [Nat.card_congr Sol.equivAlgHom.symm, Nat.card_eq_fintype_card, Sol.card]
  rfl

lemma generic_injective [Module.IsTorsionFree L.R Ω] {A : Type}
    [CommRing A] [IsDomain A] [Algebra L.R A] [Module.Finite L.R A]
    (p : A →ₐ[L.R] Ω) : Injective p := by
  let := p.toRingHom.toAlgebra
  have : IsScalarTower L.R A Ω := .of_algebraMap_eq fun x => (p.commutes x).symm
  exact Algebra.IsAlgebraic.injective_tower_top A (FaithfulSMul.algebraMap_injective L.R Ω)

namespace Make

variable (Y) in
def S : Subalgebra L.R Ω := Algebra.adjoin L.R
  (⋃ f : Y →ₐ[L.R] Ω, Set.range (f ∘ Y.basis))

variable {Ω}

instance : Module.Finite L.R (S Y Ω) := by
  have := finite_sol (Y := Y) Ω
  refine Algebra.finite_adjoin_of_finite_of_isIntegral
    (Set.finite_iUnion (fun _ => Set.finite_range _)) ?_
  intro x hx
  obtain ⟨f, i, rfl⟩ := Set.mem_iUnion.mp hx
  exact IsIntegral.map f (Algebra.IsIntegral.isIntegral _)

lemma mem (f : Y →ₐ[L.R] Ω) (x) : f x ∈ S Y Ω := by
  rw [← Y.basis.sum_repr x, map_sum]
  apply (S Y Ω).sum_mem
  intro i _
  rw [map_smul]
  exact (S Y Ω).smul_mem (Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨f,i,rfl⟩)) _

def incl (f : Y →ₐ[L.R] Ω) : Y →ₐ[L.R] (S Y Ω) :=
  f.codRestrict _ (mem f)

lemma gen : Algebra.adjoin L.R (⋃ f : Y →ₐ[L.R] (S Y Ω), Set.range f) = ⊤ := by
  have hi : Injective (S Y Ω).val := Subtype.val_injective
  apply top_unique
  suffices (S Y Ω) ≤ (Algebra.adjoin L.R (⋃ f : Y →ₐ[L.R] (S Y Ω), Set.range f)).map
      (S Y Ω).val by
    intro x _
    obtain ⟨y,hy,e⟩ := this x.property
    rwa [← hi (a₂ := x) e]
  apply Algebra.adjoin_le
  intro z hz
  obtain ⟨f, i, rfl⟩ := Set.mem_iUnion.mp hz
  exact ⟨incl f (Y.basis i), Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨incl f,_,rfl⟩),rfl⟩

variable [Module.IsTorsionFree L.R Ω]

instance : Algebra.Etale L.R (S Y Ω) := by
  have : Algebra.FormallyUnramified L.R (S Y Ω) := by
    apply Algebra.FormallyUnramified.iff_comp_injective.mpr
    intro B _ _ I h f g e
    apply AlgHom.ext_of_adjoin_eq_top gen
    intro x hx
    obtain ⟨p,y,rfl⟩ := Set.mem_iUnion.mp hx
    suffices f.comp p = g.comp p from DFunLike.congr_fun this y
    exact Algebra.FormallyUnramified.iff_comp_injective.mp inferInstance I h
      (congrArg (·.comp p) e)
  have : Algebra.FinitePresentation L.R (S Y Ω) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.Etale.of_formallyUnramified_of_flat

lemma deck (p : (S Y Ω) →ₐ[L.R] Ω) :
    ∃ g : (S Y Ω) ≃ₐ[L.R] (S Y Ω), ∀ x, (g x : Ω) = p x := by
  have hi : Injective p := by
    exact generic_injective Ω p
  have hs : Surjective (fun f : Y →ₐ[L.R] Ω => p.comp (incl f)) := by
    have := finite_sol (Y := Y) Ω
    exact Finite.surjective_of_injective fun f g h =>
      DFunLike.ext _ _ fun x => congrArg Subtype.val (hi (DFunLike.congr_fun h x))
  suffices p.range = S Y Ω from
    ⟨(AlgEquiv.ofInjective p hi).trans (Subalgebra.equivOfEq _ _ this), fun _ => rfl⟩
  apply le_antisymm
  · have : ⊤ ≤ (S Y Ω).comap p := by
      rw [← gen]
      apply Algebra.adjoin_le
      intro x hx
      obtain ⟨f,y,rfl⟩ := Set.mem_iUnion.mp hx
      exact mem (p.comp f) y
    rintro _ ⟨x,rfl⟩
    exact this (show x ∈ _ from trivial)
  · apply Algebra.adjoin_le
    intro x hx
    obtain ⟨f,i,rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨g,rfl⟩ := hs f
    exact ⟨_,rfl⟩

variable (Ω Y)

include Ω in
lemma exists_closure [IsAlgClosed Ω] : ∃ T, Closure Y T := by
  let T := Cover.ofRing L (S Y Ω)
  have : IsDomain T := inferInstanceAs (IsDomain (S Y Ω))
  have := finite_sol (Y := Y) Ω
  have := finite_sol (Y := T) Ω
  refine ⟨T, inferInstance, ?_, ?_, ?_, gen⟩
  · rw [← card_sol Ω]
    have : Nonempty (T →ₐ[L.R] Ω) := ⟨(S Y Ω).val⟩
    exact Nat.card_pos
  · exact cohesive_split cohesive_of_domain incl (fun _ _ e =>
      DFunLike.ext _ _ fun x => congrArg Subtype.val (DFunLike.congr_fun e x)) (card_sol Ω)
  · choose g hg using (deck (Y := Y) (Ω := Ω))
    refine ⟨(T →ₐ[L.R] Ω), inferInstance, g, ?_, by rw [card_sol, one_mul]⟩
    exact fun p q e => DFunLike.ext _ _ fun x => (hg p x).symm.trans
      ((congrArg (fun f : (S Y Ω) ≃ₐ[L.R] (S Y Ω) => (f x : Ω)) e).trans (hg q x))

end Make

lemma exists_generic (L : Line k) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra L.R Ω),
      IsAlgClosed Ω ∧ Module.IsTorsionFree L.R Ω ∧ Algebra.IsAlgebraic L.R Ω := by
  have := IsLocalization.isAlgebraic (FractionRing L.R) (nonZeroDivisors L.R)
  refine ⟨AlgebraicClosure (FractionRing L.R), inferInstance, inferInstance,
    inferInstance, ?_, Algebra.IsAlgebraic.trans _ (FractionRing L.R) _⟩
  exact Module.IsTorsionFree.trans (FractionRing L.R)

theorem exists_closure (Y : Cover L) : ∃ T, Closure Y T := by
  obtain ⟨Ω',_,_,_,_,_⟩ := exists_generic L
  exact Make.exists_closure Y Ω'

section

open Subgroup in
lemma generators (G : Type) [Group G] [Finite G] :
    ∃ s : Finset G, closure (s : Set G) = ⊤ ∧ 2 ^ s.card ≤ Nat.card G := by
  classical
  let := Fintype.ofFinite G
  let S := Finset.univ.filter (fun s : Finset G =>
    2 ^ s.card ≤ Nat.card (closure (s : Set G)))
  obtain ⟨s,hs,h⟩ := S.exists_max_image Finset.card (by exact ⟨∅, by simp [S]⟩)
  have h₀ := (Finset.mem_filter.mp hs).2
  refine ⟨s, top_unique ?_, h₀.trans (card_le_card_group _)⟩
  intro g _
  by_contra hno
  have hg : g ∉ s := fun hg => hno (subset_closure hg)
  let t := insert g s
  have le : closure (s : Set G) ≤ closure (t : Set G) :=
    closure_mono (by exact_mod_cast Finset.subset_insert _ _)
  have lt : Nat.card (closure (s : Set G)) < Nat.card (closure (t : Set G)) := by
    by_contra! hc
    apply hno
    rw [eq_of_le_of_card_ge le hc]
    exact subset_closure (Finset.mem_insert_self ..)
  have dbl : Nat.card (closure (s : Set G)) * 2 ≤ Nat.card (closure (t : Set G)) := by
    obtain ⟨n,en⟩ := card_dvd_of_le le
    rw [en] at lt ⊢
    exact Nat.mul_le_mul_left _ (by by_contra! hn; interval_cases n <;> simp at lt)
  have ht : t ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [show t.card = _ from Finset.card_insert_of_notMem hg, pow_succ]
    exact (Nat.mul_le_mul_right _ h₀).trans dbl
  simpa [t, hg] using h t ht

lemma normalizer {G I X : Type} [Group G] [Finite G] [Finite X] [Nonempty X]
    (a : X → G → X)
    (one : ∀ x, a x 1 = x) (mul : ∀ x g h, a x (g*h) = a (a x g) h)
    (free : ∀ x, Injective (a x)) {r : ℕ} (many : Nat.card X ≤ r * Nat.card G)
    (b : I → X → X) (inj : Injective b)
    (norm : ∀ i g, ∃ h, ∀ x, b i (a x g) = a (b i x) h) :
    ∃ n : ℕ, 2 ^ n ≤ Nat.card X ∧ Nat.card I ≤ Nat.card X ^ (r+n) := by
  choose c hc using norm
  let x : X := Classical.ofNonempty
  let φ (i : I) : G →* G :=
    ⟨⟨c i, free (b i x) (by rw [← hc, one, one])⟩, fun g h =>
      free (b i x) (by change a _ (c i _) = a _ (c i _ * c i _)
                       rw [← hc, mul, hc, hc, mul])⟩
  obtain ⟨s,gen,hs⟩ := generators G
  have le := Nat.card_le_card_of_injective _ (free x)
  let rln : Setoid X :=
    ⟨fun y z => ∃ g, a y g = z,
     ⟨fun y => ⟨1,one _⟩,
       by rintro _ _ ⟨g,rfl⟩; exact ⟨g⁻¹, by rw [← mul,mul_inv_cancel,one]⟩,
       by rintro _ _ _ ⟨g,rfl⟩ ⟨h,rfl⟩; exact ⟨_,mul ..⟩⟩⟩
  have orb : Nat.card (Quotient rln) ≤ r := by
    have i : Injective (fun p : Quotient rln × G => a p.1.out p.2) := by
      have H (q : Quotient rln) g : q = ⟦a q.out g⟧ :=
        q.out_eq.symm.trans (Quotient.sound ⟨g,rfl⟩)
      rintro ⟨q,g⟩ ⟨s,h⟩ (e : a q.out g = a s.out h)
      obtain rfl : q = s := (H q g).trans (by rw [e, ← H])
      rw [free _ e]
    have := (Nat.card_le_card_of_injective _ i).trans many
    rw [Nat.card_prod] at this
    exact le_of_mul_le_mul_right this Nat.card_pos
  have t : Injective (fun i => ((fun q : Quotient rln => b i q.out), fun g : s => c i g)) := by
    intro i j e
    have eq : φ i = φ j := MonoidHom.eq_of_eqOn_dense gen
      (fun g hg => congrFun (congrArg Prod.snd e) ⟨g,hg⟩)
    apply inj
    funext y
    obtain ⟨g,hg⟩ := Quotient.exact (Quotient.out_eq (⟦y⟧ : Quotient rln))
    rw [← hg, hc, hc]
    exact congrArg₂ a (congrFun (congrArg Prod.fst e) _) (DFunLike.congr_fun eq g)
  refine ⟨_, hs.trans le, (Nat.card_le_card_of_injective _ t).trans ?_⟩
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, show Nat.card s = s.card by simp, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right Nat.card_pos orb) (Nat.pow_le_pow_left le _)

end

lemma extend_generic
    {Ω' : Type} [Field Ω'] [Algebra L.R Ω'] [Module.IsTorsionFree L.R Ω'] [IsAlgClosed Ω']
    [Module.IsTorsionFree L.R Ω] [Algebra.IsAlgebraic L.R Ω]
    [IsDomain T] (p : T →ₐ[L.R] Ω) (q : T →ₐ[L.R] Ω') :
    ∃ σ : Ω →ₐ[L.R] Ω', ∀ x, σ (p x) = q x := by
  let := p.toRingHom.toAlgebra
  let := q.toRingHom.toAlgebra
  have : IsScalarTower L.R T Ω := .of_algebraMap_eq (fun x => (p.commutes x).symm)
  have : IsScalarTower L.R T Ω' := .of_algebraMap_eq (fun x => (q.commutes x).symm)
  have : Module.IsTorsionFree T Ω :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (generic_injective Ω p)
  have : Module.IsTorsionFree T Ω' :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (generic_injective Ω' q)
  have : Algebra.IsAlgebraic T Ω :=
    .extendScalars (FaithfulSMul.algebraMap_injective L.R T)
  let σ : Ω →ₐ[T] Ω' := IsAlgClosed.lift
  exact ⟨σ.restrictScalars L.R, σ.commutes⟩

lemma change_action {E : Type} [Field E] (ι : k →+* E) (z : E) {τ : k →+* k}
    (c : Cover.Change τ Y Y) (σ : E →+* E) (hz : σ z = z)
    (hs : ∀ x, σ (ι x) = ι (τ x)) :
    ∃ b : Y.Fiber ι z → Y.Fiber ι z,
      (∀ p x, (b p).val (c x) = σ (p.val x)) ∧
      ∀ g, ∃ h, ∀ p, b (turn p g) = turn (b p) h := by
  have (p : Y.Fiber ι z) :
      ∃ q : Y.Fiber ι z, ∀ x, q.val (c x) = σ (p.val x) := by
    let p' : Y.Fiber (ι.comp τ) z :=
      ⟨⟨σ.comp p.val.toRingHom, fun x => (congrArg σ (p.val.commutes x)).trans (hs x)⟩,
        (congrArg σ p.property).trans hz⟩
    obtain ⟨q,hq⟩ := (c.fiber ι z).surjective p'
    exact ⟨q, fun x => congrArg (fun r : Y.Fiber (ι.comp τ) z => r.val x) hq⟩
  choose b hb using this
  refine ⟨b, hb, fun g => ⟨c.equiv c g, fun p =>
    (c.fiber ι z).injective (Subtype.ext (Sol.ext (fun x => ?_)))⟩⟩
  change (b (turn p g)).val (c x) = (b p).val (c.equiv c g (c x))
  rw [hb, c.equiv_apply, hb]; rfl

section

variable {K : Type} [Field K] [Algebra k K] [Normal k K] {M : Line K} {A : Cover M}
variable (u : Cover.Change (algebraMap k K) Y A)
variable {Ω} [Algebra k Ω] [IsScalarTower k L.R Ω] [Algebra K Ω] [IsScalarTower k K Ω]

local notation "ι" => algebraMap K Ω
local notation "z" => algebraMap L.R Ω L.t
local notation "X₀" => A.Fiber ι z

include u

omit [Normal k K] in
lemma generic_lift (p : Y →ₐ[L.R] Ω) :
    ∃ q : X₀, ∀ x, q.val (u x) = p x := by
  let y : Y.Fiber ((ι).comp (algebraMap k K)) z :=
    ⟨⟨p.toRingHom, fun x => ((p.restrictScalars k).commutes x).trans
      (IsScalarTower.algebraMap_apply k K Ω x)⟩, p.commutes L.t⟩
  obtain ⟨q,hq⟩ := (u.fiber _ _).surjective y
  exact ⟨q, fun x => DFunLike.congr_fun (congrArg Subtype.val hq) x⟩

lemma generic_norm (σ : Ω →ₐ[L.R] Ω) :
    ∃ b : X₀ → X₀, (∀ p x, (b p).val (u x) = σ (p.val (u x))) ∧
      ∀ g, ∃ h, ∀ p, b (turn p g) = turn (b p) h := by
  let τ := (σ.restrictScalars k).restrictNormal K
  let c := u.ofFactor u τ.toRingHom (DFunLike.ext _ _ τ.commutes)
  obtain ⟨b,e,h⟩ := change_action ι z c σ.toRingHom (σ.commutes _) (fun x =>
    ((σ.restrictScalars k).restrictNormal_commutes K x).symm)
  exact ⟨b, fun p x => by
    have E : c (u x) = u x := u.ofFactor_apply ..
    exact (congrArg _ E.symm).trans (e p (u x)), h⟩

variable (Ω) [Module.IsTorsionFree L.R Ω] [Algebra.IsAlgebraic L.R Ω] [IsAlgClosed Ω]

include Ω in
lemma generic_degree {r : ℕ} (h : Closure Y T) (pos : 0 < Y.deg)
    (hc : Cohesive A) (hr : Rich A r) :
    ∃ n : ℕ, 2 ^ n ≤ Y.deg ∧ T.deg ≤ Y.deg ^ (r+n) := by
  obtain ⟨y⟩ : Nonempty (Y →ₐ[L.R] Ω) :=
    (Nat.card_pos_iff.mp (by rwa [card_sol])).1
  obtain ⟨x,-⟩ := generic_lift u y
  have := hc.finite x
  have : Nonempty X₀ := ⟨x⟩
  have card : Nat.card X₀ = A.deg := by
    have hz := (A.eval_isUnit x.val).ne_zero
    rw [x.property] at hz
    rw [Nat.card_eq_fintype_card, A.card_fiber hz]
  have := h.domain
  obtain ⟨p⟩ : Nonempty (T →ₐ[L.R] Ω) :=
    (Nat.card_pos_iff.mp (by rw [card_sol]; exact h.pos)).1
  choose σ hσ using extend_generic Ω (Ω' := Ω) p
  choose b hb norm using fun i => generic_norm u (σ i)
  have inj : Injective b := by
    intro i j e
    apply AlgHom.ext_of_adjoin_eq_top h.gen
    intro t ht
    obtain ⟨f,a,rfl⟩ := Set.mem_iUnion.mp ht
    obtain ⟨q,hq⟩ := generic_lift u (p.comp f)
    have hh : q.val (u a) = p (f a) := hq a
    rw [← hσ i, ← hσ j, ← hh, ← hb, ← hb, e]
  rw [← u.deg, ← card, ← card_sol Ω]
  exact normalizer turn (fun _ => rfl) (fun _ _ _ => rfl) hc.free
    (card.le.trans hr.card) b inj norm

end

theorem Closure.degree [NumberField k] [Algebra k qbar] {r : ℕ} (h : Closure Y T)
    (pos : 0 < Y.deg) (hc : Cohesive (Y.tensor qbar)) (hr : Rich (Y.tensor qbar) r) :
    ∃ n : ℕ, 2 ^ n ≤ Y.deg ∧ T.deg ≤ Y.deg ^ (r+n) := by
  obtain ⟨F,_,_,_,_,_⟩ := exists_generic L
  let := Algebra.compHom F (algebraMap k L.R)
  have : IsScalarTower k L.R F := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic k qbar :=
    .extendScalars (algebraMap ℚ k).injective
  have : IsAlgClosure k qbar := ⟨inferInstance, inferInstance⟩
  let τ : qbar →ₐ[k] F := IsAlgClosed.lift
  let := τ.toRingHom.toAlgebra
  have : IsScalarTower k qbar F := .of_algebraMap_eq fun x => (τ.commutes x).symm
  exact generic_degree F (Y.tensorChange qbar) h pos hc hr

end OAI.NumberTheory.Transcendence.Exponential.RR.K
