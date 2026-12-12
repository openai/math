module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import OAI.NumberTheory.Transcendence.Eff.AlgOps
public import Mathlib.RingTheory.Noetherian.Basic
import OAI.NumberTheory.Transcendence.Eff.MoreTools

/-!
# Effective submodules and quotients

* Submodule representation: list of generators.
* `listSet` for listing the elements of a finite set, e.g. for computing
  spans. `eff` handles e.g. ranges on finite types.
* Enumeration of submodules: for a Noetherian module, given enumeration
  of elements.
* Semidecision of membership, inclusion, equality: given module operations,
  scalar enumeration, semidecidable element equality.
* Elements of quotients represented via ambient elements. This gives
  enumeration and operations easily; semidecidable equality follows from
  semidecidable membership.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-- List all elements of a set (possibly with repetitions). -/
def listSet {α : Type u} [ERep α] (s : Set α) : ETask :=
  FIND l : List α, ∀ x, x ∈ l ↔ x ∈ s

namespace ListSetEff

@[effect] lemma empty :
    Can (ALL (α : Type u) [ERep α], listSet (∅ : Set α)) := by
  eff_intro' α
  eff_use []
  · eff
  · simp

@[effect] lemma singleton :
    Can (ALL (α : Type u) [ERep α], INPUT x : α, listSet {x}) := by
  eff_intro' α x
  eff_use [x]
  · eff
  · simp

@[effect] lemma insert :
    Can (ALL (α : Type u) [ERep α] (s : Set α), listSet s ⟶ₑ
      INPUT x, listSet (insert x s)) := by
  eff_intro' α s +hs x
  eff_obtain l hl := hs
  eff_use x::l
  · eff
  · simp [hl]

@[effect] lemma union :
    Can (ALL (α : Type u) [ERep α] (s t : Set α),
      listSet s ⟶ₑ listSet t ⟶ₑ listSet (s ∪ t)) := by
  eff_intro' α s t +hs +ht
  eff_obtain l hl := hs
  eff_obtain m hm := ht
  eff_use l ++ m
  · eff
  · simp [hl, hm]

@[effect] lemma range :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      listAll α ⟶ₑ INPUT f : α → β, listSet (Set.range f)) := by
  eff_intro' α β +all f
  eff_obtain l hl := all
  eff_use l.map f
  · eff
  · simp [hl]

@[effect] lemma image :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] (s : Set α),
      listSet s ⟶ₑ INPUT f : α → β, listSet (f '' s)) := by
  eff_intro' α β s +hs f
  eff_obtain l hl := hs
  eff_use l.map f
  · eff
  · simp [hl]

@[effect] lemma image2 :
    Can (ALL (α : Type u) (β : Type v) (γ : Type w)
        [ERep α] [ERep β] [ERep γ] (s : Set α) (t : Set β),
      listSet s ⟶ₑ listSet t ⟶ₑ INPUT f : α → β → γ, listSet (Set.image2 f s t)) := by
  eff_intro' α β γ s t +hs +ht f
  eff_obtain l hl := hs
  eff_obtain m hm := ht
  eff_use l.flatMap fun x => m.map (f x)
  · eff
  · simp [hl, hm]

@[effect] lemma univ :
    Can (ALL (α : Type u) [ERep α], listAll α ⟶ₑ listSet (Set.univ : Set α)) := by
  eff_intro' α +all
  eff_obtain l hl := all
  eff_use l
  · eff
  · simp [hl]

@[effect] lemma list :
    Can (ALL (α : Type u) [ERep α], INPUT l : List α, listSet {x | x ∈ l}) := by
  eff_intro' α l
  eff_use l
  · eff
  · exact fun _ => .rfl

@[effect] lemma finset :
    Can (ALL (α : Type u) [ERep α], INPUT s : Finset α, listSet (s : Set α)) := by
  eff_intro' α (s,h)
  eff_obtain l hl := h
  eff_use l
  · eff
  · intro x
    change x ∈ l ↔ x ∈ s.val
    rw [← hl]
    rfl

end ListSetEff

/-! ## Submodules -/

local macro "MOD " R:ident ppSpace M:ident ", " t:term : term =>
  `(ALL ($R:ident : Type*) ($M:ident : Type*)
        [Semiring $R] [AddCommMonoid $M] [Module $R $M] [ERep $M],
    $t)

namespace SubmoduleEff

open Submodule

@[effect] lemma span :
    Can (MOD R M, ALL s : Set M, listSet s ⟶ₑ getE (Submodule.span R s)) := by
  eff_intro' R M s +hs
  eff_obtain l hl := hs
  eff_use l
  · eff
  · exact congrArg _ (Set.ext hl)

@[effect] lemma bot : Can (MOD R M, getE (⊥ : Submodule R M)) := by
  eff_intro' R M
  rw [← span_empty]
  eff

@[effect] lemma sup :
    Can (MOD R M, INPUT p q : Submodule R M, getE (p ⊔ q)) := by
  eff_intro' R M (p,hp) (q,hq)
  eff_obtain l hl := hp
  eff_obtain m hm := hq
  rw [← hl, ← hm, ← span_union]
  eff

@[effect] lemma addition : Can (MOD R M, addOps (Submodule R M)) := by
  eff_intro' R M
  eff_change getE (⊥ : Submodule R M) ∧ₑ getE (fun p q : Submodule R M => p ⊔ q)
  eff

@[effect] lemma map :
    Can (MOD R M, MOD S N, ALL (σ : R →+* S) [RingHomSurjective σ],
      INPUT (p : Submodule R M) (f : M →ₛₗ[σ] N), getE (p.map f)) := by
  eff_intro' R M S N σ (p,hp) (f,hf)
  eff_obtain l hl := hp
  eff_change getE (⇑f) at hf
  rw [← hl, map_span]
  eff

@[effect] lemma range :
    Can (MOD R M, MOD S N, ALL (σ : R →+* S) [RingHomSurjective σ],
      getE (⊤ : Submodule R M) ⟶ₑ INPUT f : M →ₛₗ[σ] N, getE (LinearMap.range f)) := by
  eff_intro' R M S N σ f
  rw [LinearMap.range_eq_map]
  eff

@[effect] lemma enum :
    Can (MOD R M, ALL [IsNoetherian R M],
      enumerate M ⟶ₑ enumerate (Submodule R M)) := by
  eff_intro' R M
  eff_enum fun l : List M => Submodule.span R {x | x ∈ l}
  · intro p
    obtain ⟨s,h⟩ := IsNoetherian.noetherian p
    exact ⟨s.toList, (congrArg _ (Set.ext fun _ => Finset.mem_toList)).trans h⟩
  · eff
  · eff

@[effect] lemma enum_elements :
    Can (MOD R M, ALL [ERep R], enumerate R ⟶ₑ addOps M ⟶ₑ smulOps R M ⟶ₑ
      INPUT p : Submodule R M, enumerate p) := by
  eff_intro' R M
  eff_have alg : INPUT l : List M, enumerate (Submodule.span R {x | x ∈ l})
  · eff_list_induction x l ih
    · rw [show {x : M | x ∈ ([] : List M)} = ∅ by simp, span_empty]
      eff_enum fun _ : Unit => 0
      · exact fun z => ⟨(), Subtype.ext (mem_bot _ |>.mp z.prop).symm⟩
      · eff
      · eff
    rw [show {z | z ∈ x::l} = insert x {z | z ∈ l} by ext; simp]
    eff_enum fun p : R × (Submodule.span R {z | z ∈ l}) =>
      ⟨p.1 • x + p.2.val, mem_span_insert.mpr ⟨_, _, p.2.prop, rfl⟩⟩
    · intro z
      obtain ⟨r,w,h,e⟩ := mem_span_insert.mp z.prop
      exact ⟨(r,⟨w,h⟩), Subtype.ext e.symm⟩
    · eff
    · eff
  eff_intro (p,h)
  eff_obtain l hl := h
  rw [← hl]
  eff

@[effect] lemma mem :
    Can (MOD R M, ALL [ERep R],
      enumerate R ⟶ₑ addOps M ⟶ₑ smulOps R M ⟶ₑ semiEqE M ⟶ₑ
      INPUT (p : Submodule R M) (x : M), semi (x ∈ p)) := by
  eff_intro' R M p x
  eff_semi_via ∃ y : p, x = y.val
  · eff
  · simp

@[effect] lemma le :
    Can (MOD R M, INPUT p : Submodule R M, ALL q : Submodule R M,
      (INPUT x : M, semi (x ∈ q)) ⟶ₑ semi (p ≤ q)) := by
  eff_intro' R M (p,h) q
  eff_obtain l hl := h
  rw [← hl, span_le]
  eff_change semi (∀ x ∈ l, x ∈ q)
  eff

@[effect] lemma eq :
    Can (MOD R M, ALL [ERep R],
      enumerate R ⟶ₑ addOps M ⟶ₑ smulOps R M ⟶ₑ semiEqE M ⟶ₑ
      semiEqE (Submodule R M)) := by
  eff_intro' R M p q
  rw [le_antisymm_iff]
  eff

end SubmoduleEff

/-! ## Ideals -/

namespace IdealEff

local macro "SEMIRING " R:ident ", " t:term : term =>
  `(ALL ($R:ident : Type*) [Semiring $R] [ERep $R], $t)

@[effect] lemma span :
    Can (SEMIRING R, ALL s : Set R, listSet s ⟶ₑ getE (Ideal.span s)) := by
  eff_intro' R s
  eff_change getE (Submodule.span R s)
  eff

@[effect] lemma top :
    Can (SEMIRING R, getE (1 : R) ⟶ₑ getE (⊤ : Ideal R)) := by
  eff_intro' R
  rw [← Ideal.span_singleton_one]
  eff

@[effect] lemma one :
    Can (SEMIRING R, getE (1 : R) ⟶ₑ getE (1 : Ideal R)) := by
  eff_intro' R
  rw [Ideal.one_eq_top]
  eff

@[effect] lemma map :
    Can (SEMIRING R, SEMIRING S,
      ALL (F : Type u) [FunLike F R S] [RingHomClass F R S] (f : F),
        getE (⇑f) ⟶ₑ INPUT I : Ideal R, getE (I.map f)) := by
  eff_intro' R S F f (I,h)
  eff_obtain l hl := h
  change Ideal.span _ = _ at hl
  rw [← hl, Ideal.map_span]
  eff

@[effect] lemma mul :
    Can (SEMIRING R, getE (fun x y : R => x * y) ⟶ₑ
      INPUT I J : Ideal R, ALL [I.IsTwoSided], getE (I * J)) := by
  eff_intro' R (I,h) (J,g) @ti
  eff_obtain l hl := h
  eff_obtain m hm := g
  change Ideal.span _ = _ at hl hm
  rw [← hl] at ti ⊢
  rw [← hm, Ideal.span_mul_span, ← Set.image2_mul]
  eff

end IdealEff

/-! ## Module quotients -/

namespace ModQuotEff

local macro "RMOD " R:ident ppSpace M:ident ", " t:term : term =>
  `(ALL ($R:ident : Type*) ($M:ident : Type*) [Ring $R] [AddCommGroup $M]
        [Module $R $M] [ERep $M], $t)

local macro "QUOT " R:ident ppSpace M:ident ppSpace p:ident ", " t:term : term =>
  `(RMOD $R $M, ALL $p:ident : Submodule $R $M, $t)

@[effect] lemma mk :
    Can (QUOT R M p, INPUT x : M, getE (Submodule.Quotient.mk x : M ⧸ p)) := by
  eff_intro' R M p x
  eff_use x
  · eff
  · rfl

@[effect] lemma mkQ :
    Can (QUOT R M p, getE p.mkQ) := by
  eff_intro' R M p x
  eff_change getE (Submodule.Quotient.mk x : M ⧸ p)
  eff

@[effect] lemma split :
    Can (QUOT R M p, INPUT x : M ⧸ p, ALL A,
      eCase (INPUT y : M, ALL _ : x = Submodule.Quotient.mk y, A) ⟶ₑ
      splitOnE x A) := by
  eff_intro' R M p (x,h) A @k
  eff_obtain y e := h
  eff_change A
  eff_apply k y e.symm
  eff

@[effect] lemma enum :
    Can (QUOT R M p, enumerate M ⟶ₑ enumerate (M ⧸ p)) := by
  eff_intro' R M p
  eff_enum (Submodule.Quotient.mk (p := p))
  · exact p.mkQ_surjective
  · eff
  · eff

@[effect] lemma semiEq :
    Can (QUOT R M p,
      getE (fun x y : M => x - y) ⟶ₑ (INPUT x : M, semi (x ∈ p)) ⟶ₑ
      semiEqE (M ⧸ p)) := by
  eff_intro' R M p x y
  eff_destruct! x with [_]
  eff_destruct! y with [_]
  rw [Submodule.Quotient.eq]
  eff

@[effect] lemma decEq :
    Can (QUOT R M p,
      getE (fun x y : M => x - y) ⟶ₑ getE (fun x : M => x ∈ p) ⟶ₑ
      decEqE (M ⧸ p)) := by
  eff_intro' R M p x y
  eff_destruct! x with [_]
  eff_destruct! y with [_]
  rw [Submodule.Quotient.eq]
  eff

@[effect] lemma zero :
    Can (QUOT R M p, getE (0 : M) ⟶ₑ getE (0 : M ⧸ p)) := by
  eff_intro' R M p
  rw [← Submodule.Quotient.mk_zero]
  eff

@[effect] lemma neg :
    Can (QUOT R M p, getE (fun x : M => -x) ⟶ₑ getE (fun x : M ⧸ p => -x)) := by
  eff_intro' R M p x
  eff_destruct! x with [_]
  rw [← Submodule.Quotient.mk_neg]
  eff

@[effect] lemma add :
    Can (QUOT R M p, getE (fun x y : M => x + y) ⟶ₑ getE (fun x y : M ⧸ p => x + y)) := by
  eff_intro' R M p x y
  eff_destruct! x with [_]
  eff_destruct! y with [_]
  rw [← Submodule.Quotient.mk_add]
  eff

@[effect] lemma smul :
    Can (QUOT R M p, ALL (S : Type u) [ERep S]
        [SMul S R] [SMul S M] [IsScalarTower S R M],
      smulOps S M ⟶ₑ smulOps S (M ⧸ p)) := by
  eff_intro' R M p S s x
  eff_destruct! x with [_]
  rw [← Submodule.Quotient.mk_smul]
  eff

@[effect] lemma liftQ :
    Can (QUOT R M p, RMOD S N, ALL σ : R →+* S, INPUT f : M →ₛₗ[σ] N,
      ALL h, getE (p.liftQ f h)) := by
  eff_intro' R M p S N σ (f,g) h x
  eff_destruct! x with [y]
  eff_apply g y
  eff

@[effect] lemma mapQ :
    Can (QUOT R M p, QUOT S N q, ALL σ : R →+* S, INPUT f : M →ₛₗ[σ] N,
      ALL h, getE (p.mapQ q f h)) := by
  eff_intro' R M p S N q σ (f,g) h x
  eff_change getE (⇑f) at g
  eff_destruct! x with [y]
  eff_change getE (Submodule.Quotient.mk (f y) : N ⧸ q)
  eff

@[effect] lemma factor :
    Can (QUOT R M p, ALL (q : Submodule R M) (h : p ≤ q), getE (Submodule.factor h)) := by
  eff_intro' R M p q h x
  eff_destruct! x with [y]
  eff_change getE (Submodule.Quotient.mk y : M ⧸ q)
  eff

@[effect] lemma equiv :
    Can (QUOT R M p, ALL (q : Submodule R M) (h : p = q), getE (p.quotEquivOfEq q h)) := by
  eff_intro' R M p q h
  subst q
  eff_split <;> eff_intro x <;> eff_destruct! x with [y] <;>
    eff_change getE (Submodule.Quotient.mk y : M ⧸ p) <;> eff

end ModQuotEff

/-! ## Ring quotients -/

namespace RingQuotEff

local macro "QUOT " R:ident ppSpace I:ident ", " t:term : term =>
  `(ALL ($R:ident : Type*) [Ring $R] [ERep $R] ($I:ident : Ideal $R)
        [Ideal.IsTwoSided $I], $t)

@[effect] lemma mk : Can (QUOT R I, getE (Ideal.Quotient.mk I)) := by
  eff_intro' R I
  eff_change getE I.mkQ
  eff

@[effect] lemma one :
    Can (QUOT R I, getE (1 : R) ⟶ₑ getE (1 : R ⧸ I)) := by
  eff_intro' R I
  rw [← map_one (Ideal.Quotient.mk I)]
  eff

@[effect] lemma mul :
    Can (QUOT R I, getE (fun x y : R => x * y) ⟶ₑ getE (fun x y : R ⧸ I => x * y)) := by
  eff_intro' R I x y
  eff_destruct! x with [a]
  eff_destruct! y with [b]
  eff_via Ideal.Quotient.mk I (a*b)
  · eff
  · exact map_mul (Ideal.Quotient.mk I) a b

@[effect] lemma algebra :
    Can (QUOT R I, ALL (S : Type u) [CommSemiring S] [ERep S] [Algebra S R],
      getE (algebraMap S R) ⟶ₑ getE (algebraMap S (R ⧸ I))) := by
  eff_intro' R I S
  eff_change getE ((Ideal.Quotient.mk I).comp (algebraMap S R))
  eff

@[effect] lemma lift :
    Can (QUOT R I, ALL (S : Type u) [Semiring S] [ERep S], INPUT f : R →+* S,
      ALL h, getE (Ideal.Quotient.lift I f h)) := by
  eff_intro' R I S f h x
  eff_destruct! x with [a]
  eff_change getE (f a)
  eff

@[effect] lemma factor :
    Can (QUOT R I, ALL (J : Ideal R) [J.IsTwoSided] (h : I ≤ J),
      getE (Ideal.Quotient.factor h)) := by
  unfold Ideal.Quotient.factor
  eff

@[effect] lemma quotientMap :
    Can (QUOT R I, QUOT S J, INPUT f : R →+* S,
      ALL h, getE (Ideal.quotientMap (I := I) J f h)) := by
  unfold Ideal.quotientMap
  eff

end RingQuotEff

end OAI.NumberTheory.Transcendence.Effective
