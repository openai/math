module

public import OAI.NumberTheory.Transcendence.Geo.SA.EffBasic
public import OAI.NumberTheory.Transcendence.Eff.Finite

/-! # Tuples and finite quantification

Here we build on the effective semialgebraic operations of `EffBasic`.
See its docstring first.

* Boolean operations indexed by effective finite data.
* Effective projection and equality on finite products.
* Some tuple operations, in particular indexing by `Fin`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective
open Geo

universe u

variable [ESABase]

namespace esa

/-! ## Finite quantification

The bounded rules use predicate notation with the index the last
argument (then a membership hypothesis when applicable).
-/


@[effect] theorem forall_lt :
    Can (ECODE X, INPUT n : ℕ,
      ALL p : X → ∀ i, i < n → Prop,
        (INPUT i, ALL h : i < n, esa (fun x => p x i h)) ⟶ₑ
        esa (fun x => ∀ i h, p x i h)) := by
  eff_intro X _
  eff_apply can_nat_induction
  · eff_intro p _
    esa_via fun _ => True
    · esa_eff
    · simp
  eff_intro n ih p alg
  eff_have step := ih (fun x i h => p x i (Nat.lt_succ_of_lt h))
  · eff_intro i h
    eff_apply alg i _
    eff
  esa_via fun x => (∀ i (h : i < n), p x i (Nat.lt_succ_of_lt h)) ∧
    p x n (Nat.lt_succ_self n)
  · esa_eff
  · ext x
    constructor
    · rintro ⟨a,b⟩ i h
      rcases (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)) with hi|rfl
      · exact a i hi
      · exact b
    · exact fun f => ⟨fun _ _ => f _ _, f _ _⟩

@[effect] theorem forall_le :
    Can (ECODE X, INPUT n : ℕ,
      ALL p : X → ∀ i, i ≤ n → Prop,
        (INPUT i, ALL h : i ≤ n, esa (fun x => p x i h)) ⟶ₑ
        esa (fun x => ∀ i h, p x i h)) := by
  eff_intro X _ n p _
  esa_via fun x => ∀ i (h : i < n+1), p x i (Nat.le_of_lt_succ h)
  · esa_eff
  · ext; simp

@[effect] theorem forall_list :
    Can (ECODE X, ALL (ι : Type u) [ERep ι], INPUT l : List ι,
      ALL p : X → ∀ i, i ∈ l → Prop,
        (INPUT i, ALL h : i ∈ l, esa (fun x => p x i h)) ⟶ₑ
        esa (fun x => ∀ i h, p x i h)) := by
  eff_intro X _ ι _ l p _
  esa_via fun x => ∀ i (h : i < l.length), p x l[i] (List.getElem_mem _)
  · esa_eff
  · ext x
    constructor
    · intro f i hi
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hi
      exact f _ _
    · exact fun f _ _ => f _ _

@[effect 800] theorem forall_finite :
    Can (ECODE X, ALL (ι : Type u) [ERep ι], listAll ι ⟶ₑ
      ALL p : X → ι → Prop,
        (INPUT i, esa (fun x => p x i)) ⟶ₑ
        esa (fun x => ∀ i, p x i)) := by
  eff_intro X _ ι _ la p _
  eff_obtain l hl := la
  esa_via fun x => ∀ i ∈ l, p x i
  · esa_eff
  · simp [hl]

@[effect] theorem forall_finset :
    Can (ECODE X, ALL (ι : Type u) [ERep ι], INPUT s : Finset ι,
      ALL p : X → ∀ i, i ∈ s → Prop,
        (INPUT i, ALL h : i ∈ s, esa (fun x => p x i h)) ⟶ₑ
        esa (fun x => ∀ i h, p x i h)) := by
  eff_intro X _ ι _ (s,hs) p _
  obtain ⟨m,nodup⟩ := s
  eff_change getE m at hs
  eff_obtain l hl := hs
  subst m
  let q (x : X) (i : ι) (h : i ∈ l) := p x i (show i ∈ Finset.mk l nodup from h)
  eff_apply forall_list X ι l q
  · eff
  · eff_intro i h
    eff_change esa (fun x => p x i (show i ∈ Finset.mk l nodup from h))
    eff

@[effect] theorem exists_lt_proof :
    Can (ECODE X, INPUT b : ℕ,
      ALL p : X → ∀ i, i < b → Prop,
        (INPUT i, ALL h : i < b, esa (fun x => p x i h)) ⟶ₑ
        esa (fun x => ∃ i h, p x i h)) := by
  eff_intro X _ b p _
  esa_via fun x => ¬ ∀ i h, ¬ p x i h
  · esa_eff
  · simp

@[effect] theorem exists_lt :
    Can (ECODE X, INPUT b : ℕ,
      ALL p : X → ℕ → Prop,
        (INPUT i : ℕ, ALL _ : i < b, esa (fun x => p x i)) ⟶ₑ
        esa (fun x => ∃ i < b, p x i)) := by
  eff_intro X _ b p _
  esa_via fun x => ∃ i, ∃ _ : i < b, p x i
  · esa_eff
  · simp

@[effect] theorem exists_le_proof :
    Can (ECODE X, INPUT b : ℕ,
      ALL p : X → ∀ i, i ≤ b → Prop,
        (INPUT i, ALL h : i ≤ b, esa (fun x => p x i h)) ⟶ₑ
        esa (fun x => ∃ i h, p x i h)) := by
  eff_intro X _ b p _
  esa_via fun x => ¬ ∀ i h, ¬ p x i h
  · esa_eff
  · simp

@[effect] theorem exists_le :
    Can (ECODE X, INPUT b : ℕ,
      ALL p : X → ℕ → Prop,
        (INPUT i : ℕ, ALL _ : i ≤ b, esa (fun x => p x i)) ⟶ₑ
        esa (fun x => ∃ i ≤ b, p x i)) := by
  eff_intro X _ b p _
  esa_via fun x => ∃ i, ∃ _ : i ≤ b, p x i
  · esa_eff
  · simp

@[effect] theorem exists_list_proof :
    Can (ECODE X, ALL (ι : Type u) [ERep ι], INPUT b : List ι,
      ALL p : X → ∀ i, i ∈ b → Prop,
        (INPUT i, ALL h : i ∈ b, esa (fun x => p x i h)) ⟶ₑ
        esa (fun x => ∃ i h, p x i h)) := by
  eff_intro X _ ι _ b p _
  esa_via fun x => ¬ ∀ i h, ¬ p x i h
  · esa_eff
  · simp

@[effect] theorem exists_list :
    Can (ECODE X, ALL (ι : Type u) [ERep ι], INPUT b : List ι,
      ALL p : X → ι → Prop,
        (INPUT i : ι, ALL _ : i ∈ b, esa (fun x => p x i)) ⟶ₑ
        esa (fun x => ∃ i ∈ b, p x i)) := by
  eff_intro X _ ι _ b p _
  esa_via fun x => ∃ i, ∃ _ : i ∈ b, p x i
  · esa_eff
  · simp

@[effect] theorem exists_finset_proof :
    Can (ECODE X, ALL (ι : Type u) [ERep ι], INPUT b : Finset ι,
      ALL p : X → ∀ i, i ∈ b → Prop,
        (INPUT i, ALL h : i ∈ b, esa (fun x => p x i h)) ⟶ₑ
        esa (fun x => ∃ i h, p x i h)) := by
  eff_intro X _ ι _ b p _
  esa_via fun x => ¬ ∀ i h, ¬ p x i h
  · esa_eff
  · simp

@[effect] theorem exists_finset :
    Can (ECODE X, ALL (ι : Type u) [ERep ι], INPUT b : Finset ι,
      ALL p : X → ι → Prop,
        (INPUT i : ι, ALL _ : i ∈ b, esa (fun x => p x i)) ⟶ₑ
        esa (fun x => ∃ i ∈ b, p x i)) := by
  eff_intro X _ ι _ b p _
  esa_via fun x => ∃ i, ∃ _ : i ∈ b, p x i
  · esa_eff
  · simp

@[effect 800] theorem exists_finite :
    Can (ECODE X, ALL (ι : Type u) [ERep ι], listAll ι ⟶ₑ
      ALL p : X → ι → Prop,
        (INPUT i, esa (fun x => p x i)) ⟶ₑ
        esa (fun x => ∃ i, p x i)) := by
  eff_intro X _ ι _ _ p _
  esa_via fun x => ¬ ∀ i, ¬ p x i
  · esa_eff
  · simp

/-! ## Tuples

For the case splits it is convenient to work directly with tuples
of tasks; e.g. the esa tasks for each entry of a `Fin.cons` are themselves
a `Fin.cons`.
-/

@[effect] theorem fin_cons :
    Can (ECODE X,
      ALL (n : ℕ) (Y : Fin (n+1) → Type) [∀ i, SACode (Y i)],
      SAINPUT f : X → Y 0, SAINPUT g : X → ∀ i : Fin n, Y i.succ,
      esa (fun x => Fin.cons (α := Y) (f x) (g x))) := by
  eff_intro X _ n Y _ f _ g _
  eff_apply pi
  eff_intro i
  eff_change getE (esa (fun x => Fin.cons (α := Y) (f x) (g x) i))
  eff_via Fin.cons (α := fun _ => ETask) (esa f) (fun j => esa (fun x => g x j)) i
  · esa_eff
  · cases i using Fin.cases <;> simp

@[effect] theorem fin_snoc :
    Can (ECODE X, INPUT n : ℕ,
      ALL (Y : Fin (n+1) → Type) [∀ i, SACode (Y i)],
      SAINPUT f : X → Y (Fin.last n),
      SAINPUT g : X → ∀ i : Fin n, Y i.castSucc,
      esa (fun x => Fin.snoc (α := Y) (g x) (f x))) := by
  eff_intro X _ n Y _ f _ g _
  eff_apply pi
  eff_change getE (fun i => esa (fun x => Fin.snoc (α := Y) (g x) (f x) i))
  eff_via Fin.snoc (fun j => esa (fun x => g x j)) (esa f)
  · esa_eff
  · funext i; cases i using Fin.lastCases <;> simp

@[effect] theorem fin_insertNth :
    Can (ECODE X,
      ALL (n : ℕ) (Y : Fin (n+1) → Type) [∀ i, SACode (Y i)],
      INPUT k : Fin (n+1), SAINPUT f : X → Y k,
      SAINPUT g : X → ∀ i : Fin n, Y (k.succAbove i),
      esa (fun x => Fin.insertNth (α := Y) k (f x) (g x))) := by
  eff_intro X _ n Y _ k f _ g _
  eff_apply pi
  eff_change getE (fun i => esa (fun x => Fin.insertNth (α := Y) k (f x) (g x) i))
  eff_via Fin.insertNth k (esa f) (fun j => esa (fun x => g x j))
  · esa_eff
  · funext i; cases i using Fin.succAboveCases k <;> simp

@[effect] theorem fin_append :
    Can (ECODE X Y, INPUT m : ℕ, ALL n : ℕ,
      SAINPUT f : X → Fin m → Y, SAINPUT g : X → Fin n → Y,
      esa (fun x => Fin.append (f x) (g x))) := by
  eff_intro X _ Y _ m n f _ g _
  eff_apply pi
  eff_change getE (fun i => esa (fun x => Fin.append (f x) (g x) i))
  eff_via Fin.append (fun j => esa (fun x => f x j)) (fun j => esa (fun x => g x j))
  · esa_eff
  · funext i; cases i using Fin.addCases <;> simp

@[effect] theorem fin_tail :
    Can (ECODE X,
      ALL (n : ℕ) (Y : Fin (n+1) → Type) [∀ i, SACode (Y i)],
      SAINPUT f : X → ∀ i, Y i, esa (fun x => Fin.tail (f x))) := by
  unfold Fin.tail
  esa_eff

@[effect] theorem fin_init :
    Can (ECODE X,
      ALL (n : ℕ) (Y : Fin (n+1) → Type) [∀ i, SACode (Y i)],
      SAINPUT f : X → ∀ i, Y i, esa (fun x => Fin.init (f x))) := by
  unfold Fin.init
  esa_eff

@[effect] theorem fin_removeNth :
    Can (ECODE X,
      ALL (n : ℕ) (Y : Fin (n+1) → Type) [∀ i, SACode (Y i)],
      SAINPUT f : X → ∀ i, Y i, INPUT k, esa (fun x => Fin.removeNth k (f x))) := by
  unfold Fin.removeNth
  esa_eff

omit [ESABase] in
theorem pi_empty :
    Can (ECODE X, ALL (ι : Type) [ERep ι] [IsEmpty ι]
      (Y : ι → Type) [∀ i, SACode (Y i)] (f : X → ∀ i, Y i), esa f) := by
  eff_intro X _ ι _ _ Y _ f
  eff_apply pi
  eff_intro i
  eff_abort
  exact isEmptyElim i

omit [ESABase] in
@[effect] theorem vecEmpty :
    Can (ECODE X Y, esa (fun _ : X => Matrix.vecEmpty (α := Y))) := by
  eff_intro X _ Y _
  eff_apply pi_empty

@[effect] theorem vecCons :
    Can (ECODE X Y, ALL n : ℕ,
      SAINPUT f : X → Y, SAINPUT g : X → Fin n → Y,
      esa (fun x => Matrix.vecCons (f x) (g x))) := by
  unfold Matrix.vecCons
  esa_eff

@[effect] theorem piCongrLeft :
    Can (ECODE X, ALL (ι κ : Type) [ERep ι] [ERep κ]
      (Y : κ → Type) [∀ i, SACode (Y i)],
      INPUT e : ι ≃ κ, SAINPUT f : X → ∀ i, Y (e i),
      esa (fun x => Equiv.piCongrLeft Y e (f x))) := by
  eff_intro X _ ι κ _ _ Y _ e f _
  eff_apply pi
  eff_change getE (fun j => esa (fun x => Equiv.piCongrLeft Y e (f x) j))
  eff_via fun j => esa (fun x => f x (e.symm j))
  · esa_eff
  · funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp
    rw [e.symm_apply_apply]

@[effect] theorem piCongrLeft_symm :
    Can (ECODE X, ALL (ι κ : Type) [ERep ι] [ERep κ]
      (Y : κ → Type) [∀ i, SACode (Y i)],
      INPUT e : ι ≃ κ, SAINPUT f : X → ∀ j, Y j,
      esa (fun x => (Equiv.piCongrLeft Y e).symm (f x))) := by
  eff_intro X _ ι κ _ _ Y _ e f _
  eff_change esa (fun x i => f x (e i))
  esa_eff

@[effect] theorem update :
    Can (ECODE X, ALL (ι : Type) [ERep ι] [DecidableEq ι]
      (Y : ι → Type) [∀ i, SACode (Y i)], decEqE ι ⟶ₑ
      SAINPUT f : X → ∀ i, Y i, INPUT i : ι, SAINPUT g : X → Y i,
      esa (fun x => Function.update (f x) i (g x))) := by
  eff_intro X _ ι _ _ Y _ _ f _ i g _
  eff_apply pi
  eff_change getE (fun j => esa (fun x => Function.update (f x) i (g x) j))
  eff_via Function.update (fun j => esa (fun x => f x j)) i (esa g)
  · esa_eff
  · funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]

@[effect] theorem sum_elim :
    Can (ECODE X Y, ALL (ι κ : Type) [ERep ι] [ERep κ],
      SAINPUT f : X → ι → Y, SAINPUT g : X → κ → Y,
      esa (fun x => Sum.elim (f x) (g x))) := by
  eff_intro X _ Y _ ι κ _ _ f _ g _
  eff_apply pi
  eff_change getE (fun t => esa (fun x => Sum.elim (f x) (g x) t))
  eff_via Sum.elim (fun i => esa (fun x => f x i)) (fun j => esa (fun x => g x j))
  · esa_eff
  · funext t; cases t <;> rfl

@[effect] theorem prod_map :
    Can (ECODE X Y Y' Z Z',
      SAINPUT f : Y → Y', SAINPUT g : Z → Z',
      SAINPUT h : X → Y × Z,
      esa (fun x => Prod.map f g (h x))) := by
  unfold Prod.map
  esa_eff

omit [ESABase] in
@[effect] theorem prod_swap :
    Can (ECODE X Y Z, SAINPUT f : X → Y × Z,
      esa (fun x => (f x).swap)) := by
  unfold Prod.swap
  esa_eff

end esa

/-! ## Equality and quantification -/

@[effect] theorem saEq.pi :
    Can (ALL (ι : Type) [ERep ι] (X : ι → Type) [∀ i, SACode (X i)],
      listAll ι ⟶ₑ (INPUT i, saEq (X i)) ⟶ₑ saEq (∀ i, X i)) := by
  eff_intro ι _ X _ _ _
  eff_unbox
  esa_via fun z => ∀ i, z.1 i = z.2 i
  · esa_eff
  · simp only [funext_iff]

namespace saQuant

theorem fin_pi :
    Can (INPUT n : ℕ, ALL (X : Fin n → Type) [∀ i, SACode (X i)],
      (INPUT i, saQuant (X i)) ⟶ₑ saQuant (∀ i, X i)) := by
  eff_apply can_nat_induction
  · eff_intro X _ _
    eff_apply of_surjective Unit _ (fun _ i => i.elim0)
      (fun _ => ⟨(),funext fun i => i.elim0⟩)
    · eff_apply esa.pi_empty
    · eff
  eff_intro n ih X _ _
  eff_have := ih (fun i => X i.succ)
  · eff
  eff_apply of_surjective (X 0 × (∀ i : Fin n, X i.succ)) _
    (fun z => Fin.cons z.1 z.2)
    (fun x => ⟨(x 0, Fin.tail x), Fin.cons_self_tail x⟩)
  · esa_eff
  · eff

@[effect] theorem pi :
    Can (ALL (ι : Type) [ERep ι] (X : ι → Type) [∀ i, SACode (X i)],
      finData ι ⟶ₑ (INPUT i, saQuant (X i)) ⟶ₑ saQuant (∀ i, X i)) := by
  eff_intro ι _ X _ _ _
  eff_obtain n e := can_equiv_fin ι
  · eff
  eff_apply of_surjective _ _ (Equiv.piCongrLeft X e) (Equiv.piCongrLeft X e).surjective
  · esa_eff
  · eff_apply fin_pi
    · eff
    · eff

end saQuant

/-! ## Set operations

For membership we put the logic (rather than a structural decomposition)
in the premises of most rules. This also supports varying sets.
-/

namespace esa

omit [ESABase] in
@[effect] theorem mem_setOf :
    Can (ECODE X, ALL (Y : Type u) (f : X → Y) (p : X → Y → Prop),
      esa (fun x => p x (f x)) ⟶ₑ esa (fun x => f x ∈ {y | p x y})) := by
  simp only [Set.mem_ofPred_eq]
  eff

@[effect] theorem mem_univ :
    Can (ECODE X, ALL (Y : Type u) (f : X → Y),
      esa (fun x => f x ∈ (Set.univ : Set Y))) := by
  simp only [Set.mem_univ]
  esa_eff

@[effect] theorem mem_empty :
    Can (ECODE X, ALL (Y : Type u) (f : X → Y),
      esa (fun x => f x ∈ (∅ : Set Y))) := by
  simp
  esa_eff

@[effect] theorem mem_compl :
    Can (ECODE X, ALL (Y : Type u) (f : X → Y) (s : X → Set Y),
      esa (fun x => f x ∈ s x) ⟶ₑ esa (fun x => f x ∈ (s x)ᶜ)) := by
  simp only [Set.mem_compl_iff]
  esa_eff

@[effect] theorem mem_union :
    Can (ECODE X, ALL (Y : Type u) (f : X → Y) (s t : X → Set Y),
      esa (fun x => f x ∈ s x) ⟶ₑ esa (fun x => f x ∈ t x) ⟶ₑ
      esa (fun x => f x ∈ s x ∪ t x)) := by
  simp only [Set.mem_union]
  esa_eff

@[effect] theorem mem_inter :
    Can (ECODE X, ALL (Y : Type u) (f : X → Y) (s t : X → Set Y),
      esa (fun x => f x ∈ s x) ⟶ₑ esa (fun x => f x ∈ t x) ⟶ₑ
      esa (fun x => f x ∈ s x ∩ t x)) := by
  simp only [Set.mem_inter_iff]
  esa_eff

@[effect] theorem mem_sdiff :
    Can (ECODE X, ALL (Y : Type u) (f : X → Y) (s t : X → Set Y),
      esa (fun x => f x ∈ s x) ⟶ₑ esa (fun x => f x ∈ t x) ⟶ₑ
      esa (fun x => f x ∈ s x \ t x)) := by
  simp only [Set.mem_sdiff]
  esa_eff

universe v

@[effect] theorem mem_prod :
    Can (ECODE X, ALL (Y : Type u) (Z : Type v)
      (f : X → Y × Z) (s : X → Set Y) (t : X → Set Z),
      esa (fun x => (f x).1 ∈ s x) ⟶ₑ esa (fun x => (f x).2 ∈ t x) ⟶ₑ
      esa (fun x => f x ∈ s x ×ˢ t x)) := by
  simp only [Set.mem_prod]
  esa_eff

omit [ESABase] in
@[effect] theorem mem_singleton :
    Can (ECODE X, ALL (Y : Type u) (f g : X → Y),
      esa (fun x => f x = g x) ⟶ₑ esa (fun x => f x ∈ ({g x} : Set Y))) := by
  simp only [Set.mem_singleton_iff]
  eff

omit [ESABase] in
section

@[effect] theorem mem_preimage :
    Can (ECODE X, ALL (Y : Type u) (Z : Type v)
      (f : X → Z) (s : X → Set Y) (g : X → Z → Y),
      esa (fun x => g x (f x) ∈ s x) ⟶ₑ esa (fun x => f x ∈ g x ⁻¹' s x)) := by
  simp only [Set.mem_preimage]
  eff

@[effect] theorem mem_image :
    Can (ECODE X, ALL (Y : Type u) (Z : Type v)
      (f : X → Y) (s : X → Set Z) (g : X → Z → Y),
      esa (fun x => ∃ z ∈ s x, g x z = f x) ⟶ₑ esa (fun x => f x ∈ g x '' s x)) := by
  simp only [Set.mem_image]
  eff

@[effect] theorem mem_range :
    Can (ECODE X, ALL (Y : Type u) (Z : Type v)
      (f : X → Y) (g : X → Z → Y),
      esa (fun x => ∃ z, g x z = f x) ⟶ₑ esa (fun x => f x ∈ Set.range (g x))) := by
  simp only [Set.mem_range]
  eff

@[effect] theorem mem_iUnion :
    Can (ECODE X, ALL (Y : Type u) (Z : Sort v)
      (f : X → Y) (s : X → Z → Set Y),
      esa (fun x => ∃ i, f x ∈ s x i) ⟶ₑ esa (fun x => f x ∈ ⋃ i, s x i)) := by
  simp only [Set.mem_iUnion]
  eff

@[effect] theorem mem_iInter :
    Can (ECODE X, ALL (Y : Type u) (Z : Sort v)
      (f : X → Y) (s : X → Z → Set Y),
      esa (fun x => ∀ i, f x ∈ s x i) ⟶ₑ esa (fun x => f x ∈ ⋂ i, s x i)) := by
  simp only [Set.mem_iInter]
  eff

end

omit [ESABase] in
@[effect 1050] theorem mem_biUnion :
    Can (ECODE X, ALL (Y : Type u) (ι : Type v) (f : X → Y)
      (p : X → ι → Prop) (s : ∀ x i, p x i → Set Y),
      esa (fun x => ∃ i h, f x ∈ s x i h) ⟶ₑ
      esa (fun x => f x ∈ ⋃ i, ⋃ h, s x i h)) := by
  simp only [Set.mem_iUnion]
  eff

omit [ESABase] in
@[effect 1050] theorem mem_biInter :
    Can (ECODE X, ALL (Y : Type u) (ι : Type v) (f : X → Y)
      (p : X → ι → Prop) (s : ∀ x i, p x i → Set Y),
      esa (fun x => ∀ i h, f x ∈ s x i h) ⟶ₑ
      esa (fun x => f x ∈ ⋂ i, ⋂ h, s x i h)) := by
  simp only [Set.mem_iInter]
  eff

omit [ESABase] in
@[effect] theorem restrict :
    Can (ECODE X Y, ALL (Z : Type u) (s : Set Z) (f : Z → Y) (g : X → s),
      esa (fun x => f (g x)) ⟶ₑ esa (fun x => s.domRestrict f (g x))) := by
  unfold Set.domRestrict
  esa_eff

/-! ## Descent -/

open SACode

/-- Glue along a finite cover. -/
theorem glue :
    Can (ECODE X Y, ALL (ι : Type u) [ERep ι], listAll ι ⟶ₑ
      ALL (s : ι → Set X) (_cover : ∀ x, ∃ i, x ∈ s i),
        (INPUT i, esa (fun x => x ∈ s i)) ⟶ₑ
      ALL f : X → Y,
        (INPUT i, esa (fun x : s i => f x)) ⟶ₑ esa f) := by
  eff_intro X _ Y _ ι _ _ s cover _ f h
  let g : ∀ i, s i → Y := fun _ x => f x
  eff_change (INPUT i, esa (g i)) at h
  eff_apply of_eval
  eff_intro q
  eff_apply real_graph
  esa_via fun z => ∃ i, ∃ h : z.1 ∈ s i, eval (g i ⟨z.1,h⟩) q = z.2
  · esa_eff
  · ext z
    obtain ⟨i,hi⟩ := cover z.1
    exact ⟨fun ⟨_,_,h⟩ => h, fun h => ⟨i,hi,h⟩⟩

/-- Descend across a surjection. -/
theorem descend :
    Can (ECODE X Y Z, saQuant X ⟶ₑ saEq Y ⟶ₑ
      SAINPUT f : X → Y, ALL (_h : Function.Surjective f) (g : Y → Z),
        esa (fun x => g (f x)) ⟶ₑ esa g) := by
  eff_intro X _ Y _ Z _ _ _ f _ hf g _
  eff_apply of_eval
  eff_intro q
  eff_apply real_graph
  esa_via fun z => ∃ x, f x = z.1 ∧ eval (g (f x)) q = z.2
  · esa_eff
  · ext ⟨y,r⟩
    obtain ⟨x,rfl⟩ := hf y
    constructor
    · rintro ⟨a,ha,h⟩
      change f a = f x at ha
      rw [ha] at h
      exact h
    · exact fun h => ⟨x,rfl,h⟩

/-- Lift across an injection. -/
theorem lift :
    Can (ECODE X Y Z, saQuant Y ⟶ₑ saEq Z ⟶ₑ
      SAINPUT g : Y → Z, ALL (_h : Function.Injective g) (f : X → Y),
        esa (fun x => g (f x)) ⟶ₑ esa f) := by
  eff_intro X _ Y _ Z _ _ _ g _ hg f _
  eff_apply of_graph
  · esa_eff
  esa_via fun z => g (f z.1) = g z.2
  · esa_eff
  · simp [hg.eq_iff]

theorem equiv_symm :
    Can (ECODE X Y, saQuant X ⟶ₑ saEq Y ⟶ₑ
      ALL e : X ≃ Y, esa e ⟶ₑ esa e.symm) := by
  eff_intro X _ Y _ _ _ e _
  eff_apply lift _ _ _ e e.injective
  · eff
  · eff
  · eff
  · simp only [Equiv.apply_symm_apply]
    esa_eff

/-! ## Other predicate constructions -/

omit [ESABase] in
section

@[effect] theorem existsUnique :
    Can (ECODE X, ALL (Y : Type u) (p : X → Y → Prop),
      esa (fun x => ∃ y, p x y ∧ ∀ z, p x z → z = y) ⟶ₑ
      esa (fun x => ∃! y, p x y)) := by
  unfold ExistsUnique
  eff

@[effect] theorem set_nonempty :
    Can (ECODE X, ALL (Y : Type u) (s : X → Set Y),
      esa (fun x => ∃ y, y ∈ s x) ⟶ₑ esa (fun x => (s x).Nonempty)) := by
  unfold Set.Nonempty
  eff

@[effect] theorem subset :
    Can (ECODE X, ALL (Y : Type u) (s t : X → Set Y),
      esa (fun x => ∀ y, y ∈ s x → y ∈ t x) ⟶ₑ esa (fun x => s x ⊆ t x)) := by
  eff_intro X _ Y s t _
  eff_change esa (fun x => ∀ y, y ∈ s x → y ∈ t x)
  eff

@[effect] theorem set_eq :
    Can (ECODE X, ALL (Y : Type u) (s t : X → Set Y),
      esa (fun x => ∀ y, y ∈ s x ↔ y ∈ t x) ⟶ₑ esa (fun x => s x = t x)) := by
  simp only [Set.ext_iff]
  eff

@[effect] theorem injective :
    Can (ECODE X, ALL (Y : Type u) (Z : Type v) (f : X → Y → Z),
      esa (fun x => ∀ y z, f x y = f x z → y = z) ⟶ₑ
      esa (fun x => Function.Injective (f x))) := by
  unfold Function.Injective
  eff

@[effect] theorem surjective :
    Can (ECODE X, ALL (Y : Type u) (Z : Type v) (f : X → Y → Z),
      esa (fun x => ∀ z, ∃ y, f x y = z) ⟶ₑ
      esa (fun x => Function.Surjective (f x))) := by
  unfold Function.Surjective
  eff

@[effect] theorem bijective :
    Can (ECODE X, ALL (Y : Type u) (Z : Type v) (f : X → Y → Z),
      esa (fun x => Function.Injective (f x) ∧ Function.Surjective (f x)) ⟶ₑ
      esa (fun x => Function.Bijective (f x))) := by
  unfold Function.Bijective
  eff

end

end esa

end OAI.NumberTheory.Transcendence.Effective
