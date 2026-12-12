module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Saturated

/-! # Operations on sequent formulas

Finite conjunctions of sequents are closed under disjunction
and universal quantification. Validity for such a formula is
simply validity for each sequent (see `Cert.proves_iff`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.PP

variable {R A ι κ : Type} [CommRing R] [CommRing A]

variable (ρ : R →+* A) (a : ι → A)

/-! ## Expr operations -/

def truth : Expr R ι := equations []

@[simp] lemma holds_truth : holds truth ρ a := by
  simp [truth, holds_equations]

def conjoin (l : List (Expr R ι)) : Expr R ι :=
  l.foldr conj truth

lemma holds_conjoin (l : List (Expr R ι)) :
    holds (conjoin l) ρ a ↔ ∀ e ∈ l, holds e ρ a := by
  induction l with
  | nil => simp [conjoin]
  | cons x l ih =>
    change holds (conj x (conjoin l)) _ _ ↔ _
    simp [holds_conj, ih]

lemma holds_flatten (l : List (Expr R ι)) :
    holds l.flatten ρ a ↔ ∃ e ∈ l, holds e ρ a := by
  induction l <;> simp [holds_append, *]

/-! ## Connectives -/

namespace SeqExpr

lemma nil : seqHolds [] ρ a := by simp [seqHolds]

lemma append (x y : SeqExpr R ι) :
    seqHolds (x ++ y) ρ a ↔ seqHolds x ρ a ∧ seqHolds y ρ a :=
  List.forall_mem_append

def imp (x y : Expr R ι) : SeqExpr R ι :=
  [⟨0, reindex Sum.inl x, reindex Sum.inl y⟩]

lemma holds_imp (x y : Expr R ι) :
    seqHolds (imp x y) ρ a ↔ (holds x ρ a → holds y ρ a) := by
  simp [seqHolds, imp, sequentHolds, holds_reindex]

def pos (x : Expr R ι) : SeqExpr R ι := imp truth x
def neg (x : Expr R ι) : SeqExpr R ι := imp x []

lemma holds_pos (x : Expr R ι) :
    seqHolds (pos x) ρ a ↔ holds x ρ a := by
  simp [pos, holds_imp]

lemma holds_neg (x : Expr R ι) :
    seqHolds (neg x) ρ a ↔ ¬holds x ρ a := by
  simp [neg, holds_imp]

def changeVars (f : κ → ι) (x : SeqExpr R κ) : SeqExpr R ι :=
  x.map fun e => ⟨e.1, reindex (Sum.map f id) e.2.1, reindex (Sum.map f id) e.2.2⟩

lemma holds_changeVars (f : κ → ι) (x : SeqExpr R κ) :
    seqHolds (changeVars f x) ρ a ↔ seqHolds x ρ (a ∘ f) := by
  simp only [seqHolds, changeVars, List.forall_mem_map, sequentHolds, holds_reindex,
    Sum.elim_comp_map, Function.comp_id]

def disjOne (x y : Sequent R ι) : Sequent R ι :=
  let i := Sum.map (id : ι → ι) (Fin.castAdd (n := x.1) y.1)
  let j := Sum.map (id : ι → ι) (Fin.natAdd (m := y.1) x.1)
  ⟨x.1 + y.1, conj (reindex i x.2.1) (reindex j y.2.1),
    reindex i x.2.2 ++ reindex j y.2.2⟩

lemma holds_disjOne (x y : Sequent R ι) :
    sequentHolds (disjOne x y) ρ a ↔ sequentHolds x ρ a ∨ sequentHolds y ρ a := by
  simp only [disjOne, sequentHolds, holds_conj, holds_append, holds_reindex,
    Sum.elim_comp_map, Function.comp_id]
  constructor
  · intro h
    by_contra! g
    obtain ⟨⟨b,hb,nb⟩,c,hc,nc⟩ := g
    specialize h (Fin.append b c)
    rw [append_comp_left,append_comp_right] at h
    exact (h ⟨hb,hc⟩).elim nb nc
  · rintro (h|h) d g
    · exact .inl (h _ g.1)
    · exact .inr (h _ g.2)

def disj (x y : SeqExpr R ι) : SeqExpr R ι :=
  x.flatMap fun u => y.map (disjOne u)

lemma holds_disj (x y : SeqExpr R ι) :
    seqHolds (disj x y) ρ a ↔ seqHolds x ρ a ∨ seqHolds y ρ a := by
  simp only [disj, seqHolds, List.forall_mem_flatMap, List.forall_mem_map, holds_disjOne]
  simp only [← forall_or_right]
  simp only [← forall_or_left]

def disjoin (l : List (SeqExpr R ι)) : SeqExpr R ι :=
  l.foldr disj (pos [])

lemma holds_disjoin (l : List (SeqExpr R ι)) :
    seqHolds (disjoin l) ρ a ↔ ∃ x ∈ l, seqHolds x ρ a := by
  induction l with
  | nil => simp [disjoin,holds_pos]
  | cons x l ih =>
    change seqHolds (disj x (disjoin l)) _ _ ↔ _
    simp [holds_disj,ih]

variable {n : ℕ}

def univOne (f : κ ≃ Fin n) (x : Sequent R (ι ⊕ κ)) : Sequent R ι :=
  let i := Sum.elim (Sum.map (id : ι → ι) (Fin.castAdd x.1 ∘ f)) (Sum.inr ∘ Fin.natAdd n)
  ⟨n + x.1, reindex i x.2.1, reindex i x.2.2⟩

lemma holds_univOne (f : κ ≃ Fin n) (x : Sequent R (ι ⊕ κ)) :
    sequentHolds (univOne f x) ρ a ↔ ∀ b, sequentHolds x ρ (Sum.elim a b) := by
  simp only [univOne,sequentHolds,holds_reindex,Sum.comp_elim,Sum.elim_comp_map,
    Function.comp_id,← Function.comp_assoc, Sum.elim_comp_inr]
  refine ⟨?_,fun h _ => h _ _⟩
  intro h b c
  specialize h (Fin.append (b ∘ f.symm) c)
  rw [append_comp_left,append_comp_right,Function.comp_assoc,f.symm_comp_self,Function.comp_id] at h
  exact h

def univ (f : κ ≃ Fin n) (x : SeqExpr R (ι ⊕ κ)) : SeqExpr R ι :=
  x.map (univOne f)

lemma holds_univ (f : κ ≃ Fin n) (x : SeqExpr R (ι ⊕ κ)) :
    seqHolds (univ f x) ρ a ↔ ∀ b, seqHolds x ρ (Sum.elim a b) := by
  simp only [univ, seqHolds, List.forall_mem_map, holds_univOne]
  exact ⟨fun h b s m => h s m b,fun h s m b => h b s m⟩

/-! ## Validity -/

def Valid (ac : Bool) (x : SeqExpr R ι) : Prop :=
  ∀ w : World R ι ac, seqHolds x w.ρ w.a

theorem valid_iff [Countable R] [Countable ι] (ac : Bool) (x : SeqExpr R ι) :
    Valid ac x ↔ ∀ e ∈ x, Cert.Proves ac e.2.1 e.2.2 := by
  simp only [Cert.proves_iff]
  constructor
  · intro h e m A _ M ρ a
    have := h ⟨A,M,ρ,a ∘ Sum.inl⟩ e m (a ∘ Sum.inr)
    change holds _ ρ (Sum.elim (a ∘ Sum.inl) _) → holds _ ρ (Sum.elim (a ∘ Sum.inl) _) at this
    rwa [show Sum.elim (a ∘ Sum.inl) (a ∘ Sum.inr) = a from
      funext (fun i => by cases i <;> rfl)] at this
  · exact fun h w e m b => h e m w.model w.ρ _

end SeqExpr

end OAI.NumberTheory.Transcendence.Effective.PP
