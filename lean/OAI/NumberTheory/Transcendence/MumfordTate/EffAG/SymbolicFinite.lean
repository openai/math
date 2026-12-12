module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Symbolic

/-! # Symbols and external finite quantification -/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Symbolic

local macro "TYPE " i:ident ", " t:term : term =>
  `(ALL ($i:ident : Type*) [ERep $i], $t)

private theorem finAll :
    Can (ALL k : Prop → ETask,
      k True ⟶ₑ (ALL p q, k p ⟶ₑ k q ⟶ₑ k (p ∧ q)) ⟶ₑ
      TYPE ι, listAll ι ⟶ₑ ALL p : ι → Prop,
        (INPUT i, k (p i)) ⟶ₑ k (∀ i, p i)) := by
  eff_intro' k ι +fin p
  eff_have : INPUT l : List ι, k (∀ i ∈ l, p i)
  · eff_list_induction i l ih <;> simp <;> eff
  eff_obtain l hl := fin
  eff_kvia ∀ i ∈ l, p i
  · eff
  · simp [hl]

private theorem finAny :
    Can (ALL k : Prop → ETask,
      k False ⟶ₑ (ALL p q, k p ⟶ₑ k q ⟶ₑ k (p ∨ q)) ⟶ₑ
      TYPE ι, listAll ι ⟶ₑ ALL p : ι → Prop,
        (INPUT i, k (p i)) ⟶ₑ k (∃ i, p i)) := by
  eff_intro' k ι +fin p
  eff_have : INPUT l : List ι, k (∃ i ∈ l, p i)
  · eff_list_induction i l ih <;> simp <;> eff
  eff_obtain l hl := fin
  eff_kvia ∃ i ∈ l, p i
  · eff
  · simp [hl]

@[scoped effect 500] lemma finAllP :
    Can (SYMB R A ρ G, TYPE ι, listAll ι ⟶ₑ ALL p : ι → Prop,
      (INPUT i, kP G (p i)) ⟶ₑ kP G (∀ i, p i)) := by
  eff_intro' R A ρ G
  eff_apply finAll (kP G) eff_arrow eff_arrow eff_stop <;> eff

@[scoped effect 500] lemma finAnyP :
    Can (SYMB R A ρ G, TYPE ι, listAll ι ⟶ₑ ALL p : ι → Prop,
      (INPUT i, kP G (p i)) ⟶ₑ kP G (∃ i, p i)) := by
  eff_intro' R A ρ G
  eff_apply finAny (kP G) eff_arrow eff_arrow eff_stop <;> eff

@[scoped effect 500] lemma finAllS :
    Can (SYMB R A ρ G, TYPE ι, listAll ι ⟶ₑ ALL p : ι → Prop,
      (INPUT i, kS G (p i)) ⟶ₑ kS G (∀ i, p i)) := by
  eff_intro' R A ρ G
  eff_apply finAll (kS G) eff_arrow eff_arrow eff_stop <;> eff

@[scoped effect 500] lemma finAnyS :
    Can (SYMB R A ρ G, TYPE ι, listAll ι ⟶ₑ ALL p : ι → Prop,
      (INPUT i, kS G (p i)) ⟶ₑ kS G (∃ i, p i)) := by
  eff_intro' R A ρ G
  eff_apply finAny (kS G) eff_arrow eff_arrow eff_stop <;> eff

@[scoped effect 800] lemma memAllP :
    Can (SYMB R A ρ G, TYPE ι, ALL (β : Type*) [Membership ι β] (s : β),
      listAll {x : ι // x ∈ s} ⟶ₑ
      ALL p : (i : ι) → i ∈ s → Prop,
        (INPUT i, ALL h, kP G (p i h)) ⟶ₑ kP G (∀ i h, p i h)) := by
  eff_intro' R A ρ G ι β s p +alg
  eff_kvia ∀ i : {x : ι // x ∈ s}, p i.1 i.2
  · eff_apply finAllP
    · eff
    · eff_intro i
      eff_apply alg i.1 i.2; eff
  · simp

@[scoped effect 800] lemma memAnyP :
    Can (SYMB R A ρ G, TYPE ι, ALL (β : Type*) [Membership ι β] (s : β),
      listAll {x : ι // x ∈ s} ⟶ₑ
      ALL p : ι → Prop,
        (INPUT i, ALL _ : i ∈ s, kP G (p i)) ⟶ₑ kP G (∃ i ∈ s, p i)) := by
  eff_intro' R A ρ G ι β s p +alg
  eff_kvia ∃ i : {x : ι // x ∈ s}, p i.1
  · eff_apply finAnyP
    · eff
    · eff_intro i
      eff_apply alg i.1 i.2; eff
  · simp

@[scoped effect 800] lemma memAllS :
    Can (SYMB R A ρ G, TYPE ι, ALL (β : Type*) [Membership ι β] (s : β),
      listAll {x : ι // x ∈ s} ⟶ₑ
      ALL p : (i : ι) → i ∈ s → Prop,
        (INPUT i, ALL h, kS G (p i h)) ⟶ₑ kS G (∀ i h, p i h)) := by
  eff_intro' R A ρ G ι β s p +alg
  eff_kvia ∀ i : {x : ι // x ∈ s}, p i.1 i.2
  · eff_apply finAllS
    · eff
    · eff_intro i
      eff_apply alg i.1 i.2; eff
  · simp

@[scoped effect 800] lemma memAnyS :
    Can (SYMB R A ρ G, TYPE ι, ALL (β : Type*) [Membership ι β] (s : β),
      listAll {x : ι // x ∈ s} ⟶ₑ
      ALL p : ι → Prop,
        (INPUT i, ALL _ : i ∈ s, kS G (p i)) ⟶ₑ kS G (∃ i ∈ s, p i)) := by
  eff_intro' R A ρ G ι β s p +alg
  eff_kvia ∃ i : {x : ι // x ∈ s}, p i.1
  · eff_apply finAnyS
    · eff
    · eff_intro i
      eff_apply alg i.1 i.2; eff
  · simp

example :
    Can (SYMB R A ρ G, TYPE ι, INPUT l : List ι,
      kP G (∀ x ∈ l, ∃ _y ∈ l, ∃ _ : x ∈ l, True)) := by
  -- guarded hypothesis not decidable; use a local proof
  eff_intro' R A ρ G ι l
  eff_have : ALL p, ALL _ : p, kP G p
  · eff_intro p h
    rw [eq_true h]; eff
  eff

end OAI.NumberTheory.Transcendence.Effective.Symbolic
