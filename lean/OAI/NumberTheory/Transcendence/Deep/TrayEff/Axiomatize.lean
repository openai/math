module

public import OAI.NumberTheory.Transcendence.Deep.TrayEff.Horn

/-!
# Compiling Horn formulas

To use `weakInitial_of_axiomatize`, we need to compile our semantic
laws as Horn rules. The lemmas in this file let us discharge such
effectivity tasks by structural automation.

* `asTerm`: expressible by a term
* `asAtom`: expressible by an atom
* `axiomatize` closure rules: universal quantification over a carrier of
  the model -- or external parameters of an effective type --; conjunction;
  implication from atomic premises; finally atomic conclusions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Horn

section

variable {ι α : Type} [ERep ι] [ERep α]

def asTerm (i : ι) (x : (M : Structure ι α) → M.X i) : ETask :=
  FIND t, ∀ M, M.eval i t = x M

def asAtom (p : Structure ι α → Prop) : ETask :=
  FIND t, ∀ M, M.Holds t ↔ p M

end

local macro "LANG " i:ident ppSpace a:ident ", " t:term : term =>
  `(ALL ($i:ident $a:ident : Type) [ERep $i] [ERep $a], $t)

local macro "ELANG " i:ident ppSpace a:ident ", " t:term : term =>
  `(LANG $i $a, alphabet $i $a ⟶ₑ $t)

@[scoped effect] lemma asTerm_eval :
    Can (LANG ι α, ALL i, INPUT t, asTerm i (fun M : Structure ι α => M.eval i t)) := by
  eff_intro' ι α i t
  eff_use t
  · eff
  · intro; rfl

@[scoped effect] lemma asTerm_z :
    Can (LANG ι α, ALL i, asTerm i (fun M : Structure ι α => M.z i)) := by
  eff_intro' ι α i
  eff_use .nil
  · eff
  · intro; rfl

@[scoped effect] lemma asTerm_op :
    Can (LANG ι α, INPUT i j a, ALL x y, asTerm i x ⟶ₑ asTerm i y ⟶ₑ
      asTerm j (fun M : Structure ι α => M.op i j a (x M) (y M))) := by
  eff_intro' ι α i j a x y +hx +hy
  eff_obtain t ht := hx
  eff_obtain u hu := hy
  eff_use .node (i, a) t u
  · eff
  · intro; rw [Structure.eval, ht, hu]

@[scoped effect] lemma asAtom_eq :
    Can (LANG ι α, INPUT i, ALL x y, asTerm i x ⟶ₑ asTerm i y ⟶ₑ
      asAtom (fun M : Structure ι α => x M = y M)) := by
  eff_intro' ι α i x y +hx +hy
  eff_obtain t ht := hx
  eff_obtain u hu := hy
  eff_use (i, none, t, u)
  · eff
  · intro; dsimp only; rw [← ht, ← hu]; rfl

@[scoped effect] lemma asAtom_rel :
    Can (LANG ι α, INPUT i a, ALL x y, asTerm i x ⟶ₑ asTerm i y ⟶ₑ
      asAtom (fun M : Structure ι α => M.rel i a (x M) (y M))) := by
  eff_intro' ι α i a x y +hx +hy
  eff_obtain t ht := hx
  eff_obtain u hu := hy
  eff_use (i, some a, t, u)
  · eff
  · intro; dsimp only; rw [← ht, ← hu]; rfl

@[scoped effect low] lemma axiomatize_atom :
    Can (ELANG ι α, ALL p : Structure ι α → Prop,
      asAtom p ⟶ₑ axiomatize p) := by
  eff_intro' ι α p +hp
  eff_obtain t ht := hp
  eff_use (fun c => c = ([], t))
  eff_split
  · eff
  · constructor
    · rintro M h _ rfl _
      exact (ht M).mpr h
    · intro M _ h
      exact (ht M).mp (h _ rfl (by simp))

@[scoped effect] lemma axiomatize_imp :
    Can (ELANG ι α, ALL p q : Structure ι α → Prop,
      asAtom p ⟶ₑ axiomatize q ⟶ₑ axiomatize (fun M => p M → q M)) := by
  eff_intro' ι α p q +hp +hq
  eff_obtain t ht := hp
  eff_obtain R hR := hq
  eff_use (fun c => ∃ d, R d ∧ c = (t :: d.1, d.2))
  eff_split
  · eff
  · constructor
    · rintro M h _ ⟨d, hd, rfl⟩ k
      exact hR.1 M (h ((ht M).mp (k _ List.mem_cons_self))) d hd
        (fun s hs => k s (List.mem_cons_of_mem _ hs))
    · intro M hm h e
      exact hR.2 M hm fun d hd k =>
        h (t :: d.1, d.2) ⟨d, hd, rfl⟩ (List.forall_mem_cons.mpr ⟨(ht M).mpr e, k⟩)

@[scoped effect] lemma axiomatize_and :
    Can (LANG ι α, ALL p q : Structure ι α → Prop,
      axiomatize p ⟶ₑ axiomatize q ⟶ₑ axiomatize (fun M => p M ∧ q M)) := by
  eff_intro' ι α p q +hp +hq
  eff_obtain R hR := hp
  eff_obtain S hS := hq
  eff_use (fun c => R c ∨ S c)
  eff_split
  · eff
  · exact ⟨fun M h c => Or.rec (hR.1 M h.1 c) (hS.1 M h.2 c),
      fun M hm h => ⟨hR.2 M hm (fun c k => h c (.inl k)), hS.2 M hm (fun c k => h c (.inr k))⟩⟩

lemma axiomatize_weaken :
    Can (LANG ι α, ALL (p q : Structure ι α → Prop)
        (_ : ∀ M, p M → q M)
        (_ : ∀ M : Structure ι α, M.Generated → q M → p M),
      axiomatize q ⟶ₑ axiomatize p) := by
  eff_intro' ι α p q f g +h
  eff_obtain R hR := h
  eff_use R
  eff_split
  · eff
  · exact ⟨fun M e => hR.1 _ (f _ e), fun M hm k => g M hm (hR.2 _ hm k)⟩

/-- Universal quantification over an enumerable type. -/
@[scoped effect] lemma axiomatize_param :
    Can (LANG ι α, ALL (β : Type) [ERep β] (p : Structure ι α → β → Prop),
      enumerate β ⟶ₑ
      (INPUT x, axiomatize (fun M => p M x)) ⟶ₑ
      axiomatize (fun M => ∀ x, p M x)) := by
  eff_intro' ι α β p +_ +hp
  eff_obtain γ _ f hf := can_enum_cover β
  · eff
  eff_obtain r hr := can_choose_spec γ (fun _ => Clause ι α → Prop)
    (fun y s => Presents (fun M => p M (f y)) s)
    (fun _ s => INPUT c, semi (s c))
  · eff
  · eff_intro y
    eff_apply hp (f y)
    eff
  eff_use (fun c => ∃ y, r y c)
  eff_split
  · eff
  · constructor
    · rintro M h c ⟨y, k⟩
      exact (hr y).1 M (h (f y)) c k
    · intro M hm h x
      obtain ⟨y, rfl⟩ := hf x
      exact (hr y).2 M hm (fun c k => h c ⟨y,k⟩)

/-- A semidecidable activation condition. -/
@[scoped effect] lemma axiomatize_if :
    Can (LANG ι α, ALL (s : Prop) (p : Structure ι α → Prop),
      semi s ⟶ₑ axiomatize p ⟶ₑ axiomatize (fun M => s → p M)) := by
  eff_intro' ι α s p +_ +h
  eff_obtain R hR := h
  eff_use (fun c => s ∧ R c)
  eff_split
  · eff
  · exact ⟨fun M h c k => hR.1 M (h k.1) c k.2,
      fun M hm h hs => hR.2 M hm (fun c k => h c ⟨hs, k⟩)⟩

/-- Universal quantification over a carrier. -/
@[scoped effect] lemma axiomatize_all :
    Can (ELANG ι α, ALL i, ALL p : (M : Structure ι α) → M.X i → Prop,
      (INPUT t, axiomatize (fun M => p M (M.eval i t))) ⟶ₑ
      axiomatize (fun M => ∀ x, p M x)) := by
  eff_intro' ι α i p +h
  eff_apply axiomatize_weaken _ _ _ (fun M => ∀ t, p M (M.eval i t))
  · intro M k t; exact k _
  · intro M hm k x
    obtain ⟨t, rfl⟩ := hm i x
    exact k t
  · eff_apply axiomatize_param
    · eff
    eff_apply h

/-! ## Example -/

example :
    Can (ELANG ι α, INPUT i j a,
      axiomatize (fun M : Structure ι α =>
        (∀ x y z, M.rel j a z (M.op i j a x y) →
          M.rel i a x (M.op j i a z (M.z j))) ∧
        (∀ (k : ι) (b : α), M.z i = M.op k i b (M.z k) (M.z k)))) := by
  eff

end OAI.NumberTheory.Transcendence.Effective.Horn
