module

public import OAI.NumberTheory.Transcendence.Eff.MoreTools
import OAI.NumberTheory.Transcendence.Eff.Finite

/-!
# Symbolic computation, step 1: lower approximations

We will use formulas as **lower approximations** at a symbolic point:
to witness a proposition, we can give an r.e. disjunction of sufficient
conditions. The success criterion at each point requires:
* soundness: each condition suffices for p;
* (at certain saturated points) completeness: if p, some condition holds.

This is the task `lower sat eval p`, where sat is a flag for saturation
and eval evaluates the approximants at the point in question.

The reason to go to this trouble rather than producing formulas directly:
it allows powerful reasoning directly with the mathematics at a point,
including assuming hypotheses as needed.

* The algorithm must be uniform, so by determinism the resulting set of
  approximants can be taken the **same** at each of these points
  (see `uniform`). This includes a useful form of laziness: an r.e.
  set can be produced even if there were no points! The key lemma
  `totalize` uses ideas from `OAI.NumberTheory.Transcendence.Eff.Search`.
* Conjunction with short-circuit: if we can approximate p, and under
  the assumption p we can approximate q, then we can approximate p ∧ q.
  Disjunction similarly (assume ¬p to approximate q). For short-circuit
  we use the totalization above.
* With suitable assumptions (on saturation), we can handle quantifiers
  and even recover actual finite formulas witnessing truth over the
  space of points (later files).

These tasks are designed to play well with syntax-directed automation
(`eff`) and symbolic reasoning.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.PP

universe u v w

local macro "ENUM " α:ident ", " t:term : term =>
  `(ALL ($α:ident : Type*) [ERep $α], enumerate $α ⟶ₑ semiEqE $α ⟶ₑ $t)

def recognize {α : Type u} [ERep α] (s : α → Prop) : ETask :=
  INPUT x, semi (s x)

/-- Given a uniform solution for a family of r.e. sets `s b` (necessarily
all the same set), produce that common r.e. set. Even if there are no b's,
we still end up with some r.e. set. -/
theorem totalize :
    Can (ENUM α, ALL (β : Sort u) (s : β → α → Prop),
      (ALL b, recognize (s b)) ⟶ₑ
      SOME t : α → Prop, ensureE (∀ b, s b = t) (recognize t)) := by
  eff_intro' α β s +alg
  -- Use slots with canonical indices. Construct an r.e. set of
  -- slots (`∃ k, q x k`), then take the image.
  eff_obtain γ _ f hf := can_enum_cover α
  · eff
  eff_obtain q hq := can_choose_find γ (fun _ => ℕ → Prop)
    (fun x q => ∀ b, s b (f x) ↔ ∃ k, q k)
  · eff
  · eff_intro x
    eff_apply can_semi_test_all β (fun b => s b (f x))
    eff
  eff_use fun a => ∃ x, f x = a ∧ ∃ k, q x k
  eff_split
  · eff
  · intro b
    funext a
    apply propext
    constructor
    · obtain ⟨x,rfl⟩ := hf a
      exact fun h => ⟨x,rfl,(hq x b).mp h⟩
    · rintro ⟨x,rfl,h⟩
      exact (hq x b).mpr h

theorem produce_uniform :
    Can (ENUM α, ALL (β : Sort u) (P : β → (α → Prop) → Prop),
      (ALL b, SOME s, ensureE (P b s) (recognize s)) ⟶ₑ
      SOME s, ensureE (∀ b, P b s) (recognize s)) := by
  eff_intro' α β P +alg
  eff_obtain S (hS) := can_choose_all β (fun _ => α → Prop)
    (fun b s => ensureE (P b s) (recognize s))
  · eff_apply alg
  eff_obtain s h := totalize α β S
  · eff
  · eff
  · eff
  eff_use s
  eff_split
  · eff
  · intro b
    rw [← h b]
    exact (hS.unwrap b).1

/-! ## Lower approximation -/

structure Suffices {α : Type u} (sat : Prop) (ev : α → Prop)
    (p : Prop) (s : α → Prop) : Prop where
  sound : ∀ x, s x → ev x → p
  complete : sat → p → ∃ x, s x ∧ ev x

/-- Produce a lower approximation for `p` at a point modeled by `ev`,
complete at this point if `sat`. -/
def lower {α : Type u} [ERep α] (sat : Prop) (ev : α → Prop) (p : Prop) : ETask :=
  SOME s, ensureE (Suffices sat ev p s) (recognize s)

namespace Lower

/-- Uniform set of approximants. -/
theorem uniform :
    Can (ENUM α, ALL (β : Sort u) (sat : β → Prop) (ev : β → α → Prop) (p : β → Prop),
      (ALL b, lower (sat b) (ev b) (p b)) ⟶ₑ
      SOME s, ensureE (∀ b, Suffices (sat b) (ev b) (p b) s) (recognize s)) := by
  eff_intro' α β sat ev p +alg
  eff_apply produce_uniform α β (fun b => Suffices (sat b) (ev b) (p b))
  · eff
  · eff
  · eff_apply alg

theorem bot :
    Can (ALL (α : Type u) [ERep α] (sat : Prop) (ev : α → Prop), lower sat ev False) := by
  eff_intro' α sat ev
  eff_use fun _ => False
  eff_split
  · eff
  · exact ⟨fun _ h _ => h, fun _ => False.elim⟩

theorem singleton :
    Can (ALL (α : Type u) [ERep α] (sat : Prop) (ev : α → Prop), semiEqE α ⟶ₑ
      INPUT x, lower sat ev (ev x)) := by
  eff_intro' α sat ev x
  eff_use (x = ·)
  eff_split
  · eff
  · exact ⟨fun _ h => h ▸ id, fun _ h => ⟨x,rfl,h⟩⟩

/-- Syntactic translation compatible with semantics. -/
theorem translate :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β]
        (sat : Prop) (ev : α → Prop) (ev' : β → Prop)
        (f : α → β) (_ : ∀ x, ev' (f x) ↔ ev x) (p : Prop),
      enumerate α ⟶ₑ semiEqE β ⟶ₑ getE f ⟶ₑ
      lower sat ev p ⟶ₑ lower sat ev' p) := by
  eff_intro' α β sat ev ev' f compat p +_ +_ +_ +alg
  eff_obtain s hs := alg
  eff_use fun y => ∃ x, s x ∧ f x = y
  eff_split
  · eff
  · constructor
    · rintro _ ⟨x,h,rfl⟩ hx
      exact hs.sound _ h ((compat x).mp hx)
    · intro h g
      obtain ⟨x,hx,ex⟩ := hs.complete h g
      exact ⟨_,⟨x,hx,rfl⟩,(compat x).mpr ex⟩

/-- Short-circuit disjunction. -/
theorem or :
    Can (ENUM α, ALL (sat : Prop) (ev : α → Prop) (p q : Prop),
      lower sat ev p ⟶ₑ
      (ALL _ : ¬p, lower sat ev q) ⟶ₑ lower sat ev (p ∨ q)) := by
  eff_intro' α sat ev p q +alg +alg'
  eff_obtain s hs := alg
  eff_obtain t ht := uniform α (¬p) (fun _ => sat) (fun _ => ev) (fun _ => q)
  · eff
  · eff
  · eff_apply alg'
  eff_use fun x => s x ∨ t x
  eff_split
  · eff
  · constructor
    · rintro x (h|h) hx
      · exact .inl (hs.sound _ h hx)
      · exact or_iff_not_imp_left.mpr fun hp => (ht hp).sound _ h hx
    · intro h g
      by_cases hp : p
      · obtain ⟨x,hx,ex⟩ := hs.complete h hp
        exact ⟨_,.inl hx,ex⟩
      · obtain ⟨x,hx,ex⟩ := (ht hp).complete h (g.resolve_left hp)
        exact ⟨_,.inr hx,ex⟩

/-- Short-circuit conjunction; needs a syntactic meet operation. -/
theorem and :
    Can (ENUM α, ALL (sat : Prop) (ev : α → Prop)
        (meet : α → α → α) (_ : ∀ x y, ev (meet x y) ↔ ev x ∧ ev y)
        (p q : Prop),
      getE meet ⟶ₑ lower sat ev p ⟶ₑ
      (ALL _ : p, lower sat ev q) ⟶ₑ lower sat ev (p ∧ q)) := by
  eff_intro' α sat ev meet compat p q +_ +alg +alg'
  eff_obtain s hs := alg
  eff_obtain t ht := uniform α p (fun _ => sat) (fun _ => ev) (fun _ => q)
  · eff
  · eff
  · eff_apply alg'
  eff_use fun z => ∃ x y, s x ∧ t y ∧ meet x y = z
  eff_split
  · eff
  · constructor
    · rintro _ ⟨x,y,h,g,rfl⟩ e
      obtain ⟨ex,ey⟩ := (compat x y).mp e
      have hp := hs.sound _ h ex
      exact ⟨hp,(ht hp).sound _ g ey⟩
    · rintro h ⟨hp,hq⟩
      obtain ⟨x,hx,ex⟩ := hs.complete h hp
      obtain ⟨y,hy,ey⟩ := (ht hp).complete h hq
      exact ⟨_,⟨x,y,hx,hy,rfl⟩,(compat x y).mpr ⟨ex,ey⟩⟩

/-- Existential quantifier. `ev` takes an extra parameter (witness being
projected out). `f` implements the projection on syntax. -/
theorem exists_ :
    Can (ENUM α, ALL (β : Type u) [ERep β] (sat : Prop)
        (γ : Sort v) (ev : γ → α → Prop) (ev' : β → Prop)
        (f : α → β) (_ : ∀ x, ev' (f x) ↔ ∃ z, ev z x) (p : γ → Prop),
      semiEqE β ⟶ₑ getE f ⟶ₑ
      (ALL z, lower sat (ev z) (p z)) ⟶ₑ
      lower sat ev' (∃ z, p z)) := by
  eff_intro' α β sat γ ev ev' f compat p +_ +_ +alg
  eff_obtain s hs := uniform α γ (fun _ => sat) ev p
  · eff
  · eff
  · eff_apply alg
  eff_use fun y => ∃ x, s x ∧ f x = y
  eff_split
  · eff
  · constructor
    · rintro _ ⟨x,h,rfl⟩ e
      obtain ⟨z,e⟩ := (compat x).mp e
      exact ⟨z,(hs z).sound _ h e⟩
    · rintro h ⟨z,hz⟩
      obtain ⟨x,hx,e⟩ := (hs z).complete h hz
      exact ⟨_,⟨x,hx,rfl⟩,(compat x).mpr ⟨z,e⟩⟩

/-- Compactness for covers by syntax. -/
def Compact {α : Type u} {γ : Sort v} (ev : γ → α → Prop) :=
  ∀ s : α → Prop, (∀ z, ∃ x, s x ∧ ev z x) →
    ∃ l : List α, (∀ x ∈ l, s x) ∧ ∀ z, ∃ x ∈ l, ev z x

/-- Universal quantifier. `ev` takes an extra parameter. `f` implements
universal quantification of a finite disjunction. -/
theorem forall_ :
    Can (ENUM α, ALL (β : Type u) [ERep β] (sat : Prop)
        (γ : Sort v) (ev : γ → α → Prop) (ev' : β → Prop)
        (_ : sat → Compact ev)
        (f : List α → β) (_ : ∀ l, ev' (f l) ↔ ∀ z, ∃ x ∈ l, ev z x) (p : γ → Prop),
      semiEqE β ⟶ₑ getE f ⟶ₑ
      (ALL z, lower sat (ev z) (p z)) ⟶ₑ
      lower sat ev' (∀ z, p z)) := by
  eff_intro' α β sat γ ev ev' compact f compat p +_ +_ +alg
  eff_obtain s hs := uniform α γ (fun _ => sat) ev p
  · eff
  · eff
  · eff_apply alg
  eff_use fun y => ∃ l, (∀ x ∈ l, s x) ∧ f l = y
  eff_split
  · eff
  · constructor
    · rintro _ ⟨l,h,rfl⟩ e z
      obtain ⟨x,m,e⟩ := (compat l).mp e z
      exact (hs z).sound _ (h x m) e
    · intro h g
      obtain ⟨l,hl,e⟩ := compact h s (fun z => (hs z).complete h (g z))
      exact ⟨_,⟨l,hl,rfl⟩,(compat l).mpr e⟩

/-- If the saturated points are covered, all points are covered by a finite
subfamily. -/
def CompactFrom {α : Type u} {γ : Sort v} (sat : γ → Prop) (ev : γ → α → Prop) :=
  ∀ s : α → Prop, (∀ z, sat z → ∃ x, s x ∧ ev z x) →
    ∃ l : List α, (∀ x ∈ l, s x) ∧ ∀ z, ∃ x ∈ l, ev z x

/-- If the syntax has a validity procedure (for finite disjunctions), we can
semidecide validity via lower approximations. -/
theorem validity :
    Can (ENUM α, ALL (γ : Sort v) (sat : γ → Prop) (ev : γ → α → Prop)
        (_ : CompactFrom sat ev) (p : γ → Prop),
      (INPUT l : List α, semi (∀ z, ∃ x ∈ l, ev z x)) ⟶ₑ
      (ALL z, lower (sat z) (ev z) (p z)) ⟶ₑ semi (∀ z, p z)) := by
  eff_intro' α γ sat ev compact p +_ +alg
  eff_obtain s hs := uniform α γ sat ev p
  · eff
  · eff
  · eff_apply alg
  eff_semi_via ∃ l : List α, (∀ x ∈ l, s x) ∧ ∀ z, ∃ x ∈ l, ev z x
  · eff
  · constructor
    · rintro ⟨l,h,e⟩ z
      obtain ⟨x,m,e⟩ := e z
      exact (hs z).sound _ (h x m) e
    · intro h
      exact compact s (fun z g => (hs z).complete g (h z))

section
variable {α : Type u} {β : Type v} {γ : Sort w}
  {sat : γ → Prop} {ev : γ → α → Prop} {ev' : γ → β → Prop}

theorem CompactFrom.translate (hc : CompactFrom sat ev')
    (f : α → β) (h : ∀ z x, ev' z (f x) ↔ ev z x) :
    CompactFrom sat ev := by
  intro s hs
  obtain ⟨l,hl,e⟩ := hc (fun y => ∃ x, s x ∧ f x = y) (by
    intro z a
    obtain ⟨x,m,g⟩ := hs z a
    exact ⟨_,⟨x,m,rfl⟩,(h z x).mpr g⟩)
  choose g hg eg using (fun y : {y // y ∈ l} => hl y.val y.property)
  refine ⟨l.attach.map g, ?_, ?_⟩
  · intro x m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    exact hg y
  · intro z
    obtain ⟨y,m,r⟩ := e z
    refine ⟨g ⟨y,m⟩, List.mem_map.mpr ⟨⟨y,m⟩, List.mem_attach .., rfl⟩, ?_⟩
    rwa [← h, eg]

theorem Compact.translate (hc : Compact ev')
    (f : α → β) (h : ∀ z x, ev' z (f x) ↔ ev z x) :
    Compact ev := by
  have hc' : CompactFrom (fun _ => True) ev' :=
    fun s hs => hc s (fun z => hs z trivial)
  exact fun s hs => hc'.translate f h s (fun z _ => hs z)
end

/-- With lower approximations for p and its negation, we can determine a
finite disjunction representing p. -/
theorem reconstruct :
    Can (ENUM α, ENUM β, ALL (γ : Sort v) (sat : γ → Prop)
        (ev : γ → α → Prop) (ev' : γ → β → Prop)
        (_ : CompactFrom sat (fun z => Sum.elim (ev z) (ev' z))) (p : γ → Prop),
      (INPUT l : List (α ⊕ β), semi (∀ z, ∃ t ∈ l, Sum.elim (ev z) (ev' z) t)) ⟶ₑ
      (ALL z, lower (sat z) (ev z) (p z)) ⟶ₑ
      (ALL z, lower (sat z) (ev' z) (¬p z)) ⟶ₑ
      FIND l : List α, ∀ z, (∃ x ∈ l, ev z x) ↔ p z) := by
  eff_intro' α β γ sat ev ev' compact p +_ +alg +alg'
  eff_obtain s hs := uniform α γ sat ev p
  · eff
  · eff
  · eff_apply alg
  eff_obtain s' hs' := uniform β γ sat ev' (fun z => ¬p z)
  · eff
  · eff
  · eff_apply alg'
  eff_obtain l hl : FIND l : List (α ⊕ β),
      (∀ t ∈ l, Sum.elim s s' t) ∧ ∀ z, ∃ t ∈ l, Sum.elim (ev z) (ev' z) t
  · eff_search
    · apply compact
      intro z h
      by_cases hp : p z
      · obtain ⟨x,m,g⟩ := (hs z).complete h hp
        exact ⟨.inl x,m,g⟩
      · obtain ⟨y,m,g⟩ := (hs' z).complete h hp
        exact ⟨.inr y,m,g⟩
    · eff
    · eff_have : recognize (Sum.elim s s')
      · eff_intro t
        eff_destruct! t with [x] [y]
        · eff_change semi (s x)
          eff
        · eff_change semi (s' y)
          eff
      eff
  eff_use l.filterMap (Sum.elim some (fun _ => none))
  · eff
  · intro z
    constructor
    · rintro ⟨x,m,g⟩
      obtain ⟨t,ht,h⟩ := List.mem_filterMap.mp m
      cases t with
      | inl y =>
        obtain rfl : y = x := Option.some.inj h
        exact (hs z).sound _ (hl.1 _ ht) g
      | inr => cases h
    · intro hp
      obtain ⟨x|y,m,g⟩ := hl.2 z
      · exact ⟨x,List.mem_filterMap.mpr ⟨_,m,rfl⟩,g⟩
      · exact False.elim ((hs' z).sound _ (hl.1 _ m) g hp)

end Lower

end OAI.NumberTheory.Transcendence.Effective.PP
