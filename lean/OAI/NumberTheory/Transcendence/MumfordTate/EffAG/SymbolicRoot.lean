module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Terms

/-! # Entering / leaving symbolic mode

* `semi (Every R fun A _ _ ρ => ...)` via symbolic computation with
  arbitrary local ring A → `kS`. Also `EveryAC`.
* `eff_apply introEpp`: reduce production of a coherent formula (`epp`)
  to symbolic computation → `kP`. Also `introEppAC`.
* Conversely formulas and `epp` can be used during symbolic computation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Symbolic

open PP

section
variable (R : Type) [CommRing R]

abbrev Sentence :=
  ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A], (R →+* A) → Prop

abbrev SentenceAC :=
  ∀ ⦃A : Type⦄ [Field A] [IsAlgClosed A], (R →+* A) → Prop

def Every (p : Sentence R) : Prop :=
  ∀ ⦃A : Type⦄ [CommRing A] [IsLocalRing A] (ρ : R →+* A), p ρ

def EveryAC (p : SentenceAC R) : Prop :=
  ∀ ⦃A : Type⦄ [Field A] [IsAlgClosed A] (ρ : R →+* A), p ρ

end

scoped macro "LOCALMODEL " R:term:max ppSpace A:ident r:ident G:ident ", " t:term : term =>
  `(ALL ($A:ident : Type) [CommRing $A] [IsLocalRing $A]
        ($r:ident : $R →+* $A) ($G:ident : Ctx $r), $t)

scoped macro "ACMODEL " R:term:max ppSpace A:ident r:ident G:ident ", " t:term : term =>
  `(ALL ($A:ident : Type) [Field $A] [IsAlgClosed $A]
        ($r:ident : $R →+* $A) ($G:ident : Ctx $r), $t)

/-! ## Using compactness -/

private lemma validity :
    Can (ER R, FIN ι, INPUT ac : Bool, ALL (B : Type 1)
        (f : B → World R ι ac) (_ : Function.Surjective f) (p : B → Prop),
      (ALL w, kS (ρ := (f w).ρ) ⟨(f w).a⟩ (p w)) ⟶ₑ
      semi (∀ w, p w)) := by
  simp only [kS_eq]
  eff_intro' R +r ι +i ac B f hf p +alg
  have := SyntaxEff.ring_countable r.can
  have := SyntaxEff.fin_finite i.can
  have compact : Lower.CompactFrom (fun w => Saturated (f w).ρ)
      (fun w e => seqHolds e (f w).ρ (f w).a) := by
    intro s h
    obtain ⟨l,hl,g⟩ := compact_world R ι ac s (by
      intro v; obtain ⟨w,rfl⟩ := hf v; exact h w)
    exact ⟨l,hl,fun w => g (f w)⟩
  eff_apply Lower.validity _ _ _ _ compact p
  · eff
  · eff
  · eff_intro l
    eff_semi_via SeqExpr.Valid ac (SeqExpr.disjoin l)
    · eff
    · simp only [SeqExpr.Valid,SeqExpr.holds_disjoin]
      exact hf.forall
  · eff_intro w
    eff_apply alg w <;> eff

private lemma reconstruct :
    Can (ER R, FIN ι, INPUT ac : Bool, ALL p : World R ι ac → Prop,
      (ALL w, kP (ρ := w.ρ) ⟨w.a⟩ (p w)) ⟶ₑ
      FIND e, ∀ w, holds e w.ρ w.a ↔ p w) := by
  simp only [kP_eq]
  eff_intro' R +r ι +i ac p +alg
  have := SyntaxEff.ring_countable r.can
  have := SyntaxEff.fin_finite i.can
  let pos (w : World R ι ac) e := holds e w.ρ w.a
  let neg w e := ¬pos w e
  let translate : Expr R ι ⊕ Expr R ι → SeqExpr R ι :=
    Sum.elim SeqExpr.pos SeqExpr.neg
  have tr (w : World R ι ac) (t) :
      seqHolds (translate t) w.ρ w.a ↔ Sum.elim (pos w) (neg w) t := by
    cases t
    · exact SeqExpr.holds_pos ..
    · exact SeqExpr.holds_neg ..
  eff_obtain l hl := Lower.reconstruct _ _ _ _ pos neg
    ((compact_world R ι ac).translate translate tr) p
  · eff
  · eff
  · eff
  · eff
  · eff_intro m
    eff_semi_via SeqExpr.Valid ac (SeqExpr.disjoin (m.map translate))
    · unfold translate; eff
    · simp only [SeqExpr.Valid, SeqExpr.holds_disjoin, List.mem_map, and_true,
        existsAndEq, tr]
  · eff_intro w
    eff_apply alg w eff_fst <;> eff
  · eff_intro w
    eff_apply alg w eff_snd <;> eff
  eff_use l.flatten
  · eff
  · intro w
    rw [holds_flatten]
    exact hl w

/-! ## Validity -/

local instance worldLocal {R ι : Type} [CommRing R] (w : World R ι false) :
    IsLocalRing w.A :=
  Cert.model_false_iff.mp w.model

@[scoped effect] lemma semiEvery :
    Can (ER R, ALL p : Sentence R, (LOCALMODEL R A ρ G, kS G (p ρ)) ⟶ₑ semi (Every R p)) := by
  eff_intro' R p +alg
  eff_semi_via ∀ w : World R Empty false, p w.ρ
  · eff_apply validity R Empty false _ id (fun x => ⟨_,rfl⟩)
    · eff
    · eff
    · eff
    · eff_intro w
      eff_apply alg w.A w.ρ ⟨w.a⟩
  · exact ⟨fun h A _ _ ρ => h ⟨A,Cert.model_false_iff.mpr ‹_›,ρ,0⟩, fun h w => h w.ρ⟩

-- Use bundles with field structure to avoid transport.
private structure ACWorld (R : Type) [CommRing R] where
  A : Type
  [fld : Field A]
  [ac : IsAlgClosed A]
  ρ : R →+* A

attribute [local instance] ACWorld.fld ACWorld.ac

@[scoped effect] lemma semiEveryAC :
    Can (ER R, ALL p : SentenceAC R, (ACMODEL R A ρ G, kS G (p ρ)) ⟶ₑ semi (EveryAC R p)) := by
  eff_intro' R p +alg
  let f (w : ACWorld R) : World R Empty true :=
    ⟨w.A,Cert.model_true_iff.mpr w.ac,w.ρ,0⟩
  have hf : Function.Surjective f := by
    rintro ⟨A,M,ρ,a⟩
    obtain rfl : a = 0 := Subsingleton.elim ..
    let := M.isField.toField
    have : IsAlgClosed A := Cert.model_true_iff.mp M
    exact ⟨⟨A,ρ⟩,rfl⟩
  eff_semi_via ∀ w : ACWorld R, p w.ρ
  · eff_apply validity R Empty true _ f hf
    · eff
    · eff
    · eff
    · eff_intro w
      eff_apply alg w.A w.ρ ⟨(0 : Empty → w.A)⟩
  · exact ⟨fun h A _ _ ρ => h ⟨A,ρ⟩, fun h w => h w.ρ⟩

/-! ## Formula production -/

private lemma tupleCtx :
    Can (SYMB R A ρ G, EXTENDING G H, kTuple H G.val) := by
  eff_intro' R A ρ G
  eff_apply wkTuple R A ρ G
  eff

lemma introEpp :
    Can (ER R, FIN ι, ALL p : Pred R ι,
      (LOCALMODEL R A ρ G, ALL a, (EXTENDING G H, kTuple H a) ⟶ₑ kP G (p ρ a)) ⟶ₑ epp p) := by
  eff_intro' R ι p +alg
  eff_obtain e he := reconstruct R ι false (fun w => p w.ρ w.a)
  · eff
  · eff
  · eff
  · eff_intro w
    eff_apply alg w.A w.ρ ⟨w.a⟩ w.a
    eff_apply tupleCtx R w.A w.ρ ⟨w.a⟩
  eff_use e
  · eff
  · exact fun A _ _ ρ a => he ⟨A,Cert.model_false_iff.mpr ‹_›,ρ,a⟩

lemma introEppAC :
    Can (ER R, FIN ι, ALL p : Pred R ι,
      (ACMODEL R A ρ G, ALL a, (EXTENDING G H, kTuple H a) ⟶ₑ kP G (p ρ a)) ⟶ₑ eppAC p) := by
  eff_intro' R ι p +alg
  eff_obtain e he := reconstruct R ι true
    (fun w => letI := w.model.isField.toField; p w.ρ w.a)
  · eff
  · eff
  · eff
  · eff_intro w
    let := w.model.isField.toField
    have : IsAlgClosed w.A := Cert.model_true_iff.mp w.model
    eff_apply alg w.A w.ρ ⟨w.a⟩ w.a
    eff_apply tupleCtx R w.A w.ρ ⟨w.a⟩
  eff_use e
  · eff
  · exact fun A _ _ ρ a => he ⟨A,Cert.model_true_iff.mpr ‹_›,ρ,a⟩

open Lean Meta OAI.NumberTheory.Transcendence.Effective.Tactic in
elab &"eff_reveal_epp" : tactic =>
  holeTactic fun hole => changeTask hole (fun task => do
    let some t ← whnfUntil task ``epp
      | throwError "expected epp"
    return t) none

/-- For producing `epp` data. Reduce to symbolic computation;
expects to solve the enumRing and finData goals. -/
macro &"eff_symbolic" : tactic =>
  `(tactic| (
    eff_reveal_epp
    eff_apply introEpp
    · eff
    · eff))

/-! ## Semantics -/

@[scoped effect] lemma solvesP :
    Can (SYMB R A ρ G, RR S, IDX ι,
      INPUT E : Eqns S ι, ALL σ : S →+* A, kBase G σ ⟶ₑ
      ALL a, kTuple G a ⟶ₑ kP G (E.Solves σ a)) := by
  unfold Eqns.Solves
  eff

@[scoped effect] lemma clauseP :
    Can (SYMB R A ρ G, RR S, IDX ι,
      INPUT c : Clause S ι, ALL σ : S →+* A, kBase G σ ⟶ₑ
      ALL a, kTuple G a ⟶ₑ kP G (clauseHolds c σ a)) := by
  unfold clauseHolds
  eff

@[scoped effect] lemma exprP :
    Can (SYMB R A ρ G, RR S, IDX ι,
      INPUT e : Expr S ι, ALL σ : S →+* A, kBase G σ ⟶ₑ
      ALL a, kTuple G a ⟶ₑ kP G (holds e σ a)) := by
  unfold holds
  eff

lemma fromEpp :
    Can (RR S, IDX ι, ALL p : Pred S ι, epp p ⟶ₑ
      RR R, LOCALMODEL R A ρ G, ALL σ : S →+* A, kBase G σ ⟶ₑ
        ALL a, kTuple G a ⟶ₑ kP G (p σ a)) := by
  eff_intro' S ι p +alg R A ρ G σ a
  eff_obtain e he := alg
  rw [← he σ a]
  eff

lemma fromEppAC :
    Can (RR S, IDX ι, ALL p : Pred S ι, eppAC p ⟶ₑ
      RR R, ACMODEL R A ρ G, ALL σ : S →+* A, kBase G σ ⟶ₑ
        ALL a, kTuple G a ⟶ₑ kP G (p σ a)) := by
  eff_intro' S ι p +alg R A ρ G σ a
  eff_obtain e he := alg
  rw [← he σ a]
  eff

/-- Wrapper for predicate applications, triggering the eff rule via epp. -/
def applied {S A ι : Type} [CommRing S] [CommRing A] [IsLocalRing A]
    (p : Pred S ι) (σ : S →+* A) (a : ι → A) : Prop :=
  p σ a

@[scoped effect] lemma appliedP :
    Can (RR S, IDX ι, ALL p : Pred S ι, epp p ⟶ₑ
      RR R, LOCALMODEL R A ρ G, ALL σ : S →+* A, kBase G σ ⟶ₑ
        ALL a, kTuple G a ⟶ₑ kP G (applied p σ a)) :=
  fromEpp

@[scoped effect low] lemma appliedACP :
    Can (RR S, IDX ι, ALL p : Pred S ι, eppAC p ⟶ₑ
      RR R, ACMODEL R A ρ G, ALL σ : S →+* A, kBase G σ ⟶ₑ
        ALL a, kTuple G a ⟶ₑ kP G (applied p σ a)) :=
  fromEppAC

@[scoped effect low] lemma eppToAc :
    Can (RR S, IDX ι, ALL p : Pred S ι, epp p ⟶ₑ eppAC p) := by
  eff_intro' S ι p +alg
  eff_obtain e he := alg
  eff_use e
  · eff
  · exact fun _ _ _ ρ => he ρ

@[scoped effect] lemma semiCodes :
    Can (ER R, FIN ι, ALL p : Pred R ι, epp p ⟶ₑ INPUT e, semi (Codes e p)) := by
  eff_intro' R ι p e
  eff_change semi (Every R (fun _ _ _ ρ => ∀ a, holds e ρ a ↔ applied p ρ a))
  eff

@[scoped effect] lemma semiCodesAC :
    Can (ER R, FIN ι, ALL p : Pred R ι, eppAC p ⟶ₑ INPUT e, semi (CodesAC e p)) := by
  eff_intro' R ι p e
  eff_change semi (EveryAC R (fun _ _ _ ρ => ∀ a, holds e ρ a ↔ applied p ρ a))
  eff

@[scoped effect] lemma semiSub :
    Can (ER R, FIN ι, ALL p q : Pred R ι, epp p ⟶ₑ epp q ⟶ₑ semi (IsSub p q)) := by
  eff_intro' R ι p q
  eff_change semi (Every R (fun _ _ _ ρ => ∀ a, applied p ρ a → applied q ρ a))
  eff

@[scoped effect] lemma semiSubAC :
    Can (ER R, FIN ι, ALL p q : Pred R ι,
      eppAC p ⟶ₑ eppAC q ⟶ₑ semi (IsSubAC p q)) := by
  eff_intro' R ι p q
  eff_change semi (EveryAC R (fun _ _ _ ρ => ∀ a, applied p ρ a → applied q ρ a))
  eff

/-! ## Example -/

example :
    Can (ER R, FIN ι, INPUT E : Eqns R ι,
      epp (fun A _ _ ρ a => ∃ s : A, IsUnit s ∧ E.Solves ρ (fun i => a i * s))) := by
  eff_intro' R ι E
  eff_symbolic
  eff

end OAI.NumberTheory.Transcendence.Effective.Symbolic
