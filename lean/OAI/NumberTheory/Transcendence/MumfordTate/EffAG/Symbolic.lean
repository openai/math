module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SyntaxEff

/-! # Symbolic computation

A logic for computing with coherent formulas. We can work with a single
model, executing algorithms (using the very same eff framework as usual)
and reasoning mathematically. The uniformity in the model is crucial here.
Typical use:

* To check validity of a statement of sequent form, use `Every` (or
  `EveryAC`) and symbolically compute the statement.
* To produce a coherent formula for a predicate, symbolically compute it.
* Statements may include quantifiers over tuples and even (later) scheme
  points.

Symbolic computation can make full use of the mathematical context,
e.g., we may short-circuit conjunctions and thus make use of a
hypothesis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Symbolic

open PP

section
variable {R A : Type} [CommRing R] [CommRing A]

/-- A context of symbolic variables and their values in our model. -/
structure Ctx (ρ : R →+* A) where
  {I : Type}
  [rep : ERep I]
  val : I → A

attribute [instance] Ctx.rep

variable {ρ : R →+* A}

@[implicit_reducible]
def Ctx.snoc (G : Ctx ρ) {ι : Type} [ERep ι] (a : ι → A) : Ctx ρ :=
  ⟨Sum.elim G.val a⟩

abbrev Ctx.push (G : Ctx ρ) (x : A) :=
  G.snoc (fun _ : Unit => x)

/-- Data that H is an extension of G. Include a partial inverse
for recovering finite data (enumeration). -/
def kExt (G H : Ctx ρ) : ETask :=
  FIND p : (G.I → H.I) × (H.I → Option G.I),
    H.val ∘ p.1 = G.val ∧ ∀ i, p.2 (p.1 i) = some i

variable [ERep R]

/-- Lower approximation. -/
def kLo (G : Ctx ρ) (p : Prop) :=
  lower (Saturated ρ) (fun e => holds e ρ G.val) p

/-- Upper approximation, i.e. lower approximation to ¬p by negated formulas. -/
def kHi (G : Ctx ρ) (p : Prop) :=
  lower (Saturated ρ) (fun e => ¬holds e ρ G.val) (¬p)

/-- Sequent lower approximation. -/
def kSeq (G : Ctx ρ) (p : Prop) :=
  lower (Saturated ρ) (fun e => seqHolds e ρ G.val) p

/-- Coherent symbolic computation (via lower and upper approximations). -/
def kP (G : Ctx ρ) (p : Prop) : ETask :=
  ⟨(enumRing R ⟶ₑ finData G.I ⟶ₑ (kLo G p ∧ₑ kHi G p)).criterion⟩

/-- Sequent symbolic computation. -/
def kS (G : Ctx ρ) (p : Prop) : ETask :=
  ⟨(enumRing R ⟶ₑ finData G.I ⟶ₑ kSeq G p).criterion⟩

lemma kP_eq (G : Ctx ρ) (p : Prop) :
    kP G p = (enumRing R ⟶ₑ finData G.I ⟶ₑ (kLo G p ∧ₑ kHi G p)) :=
  rfl

lemma kS_eq (G : Ctx ρ) (p : Prop) :
    kS G p = (enumRing R ⟶ₑ finData G.I ⟶ₑ kSeq G p) :=
  rfl

end

/-! ## Extensions -/

local macro "CTX0 " R:ident A:ident r:ident G:ident ", " t:term : term =>
  `(ALL ($R:ident : Type) ($A:ident : Type) [CommRing $R] [CommRing $A]
        ($r:ident : $R →+* $A) ($G:ident : Ctx $r), $t)

/-- Binder for symbolic contexts. -/
scoped macro "SYMB " R:ident A:ident r:ident G:ident ", " t:term : term =>
  `(RR $R, ALL ($A:ident : Type) [CommRing $A]
        ($r:ident : $R →+* $A) ($G:ident : Ctx $r), $t)

/-- Binder: in every extension. -/
scoped macro "EXTENDING " G:term:max ppSpace H:ident ", " t:term : term =>
  `(ALL $H:ident, kExt $G $H ⟶ₑ $t)

@[scoped effect high] lemma ext_refl :
    Can (CTX0 R A ρ G, kExt G G) := by
  eff_intro' R A ρ G
  eff_use (id,some)
  · eff
  · exact ⟨rfl,fun _ => rfl⟩

lemma ext_trans :
    Can (CTX0 R A ρ G, EXTENDING G H, EXTENDING H K, kExt G K) := by
  eff_intro' R A ρ G H +h K +k
  eff_obtain p hp := h
  eff_obtain q hq := k
  eff_use (q.1 ∘ p.1, fun i => (q.2 i).bind p.2)
  · eff
  · exact ⟨by dsimp only; rw [← Function.comp_assoc,hq.1,hp.1],
      fun i => by simp [hq.2,hp.2]⟩

@[scoped effect] lemma ext_snoc :
    Can (CTX0 R A ρ G, EXTENDING G H, IDX ι, ALL a : ι → A, kExt G (H.snoc a)) := by
  eff_intro' R A ρ G H +h ι a
  eff_apply ext_trans R A ρ G H
  · eff
  · eff_use (Sum.inl, Sum.elim some (fun _ => none))
    · eff
    · exact ⟨rfl,fun _ => rfl⟩

lemma ext_lift :
    Can (CTX0 R A ρ G, EXTENDING G H, IDX ι, ALL a : ι → A,
      kExt (G.snoc a) (H.snoc a)) := by
  eff_intro' R A ρ G H +h ι a
  eff_obtain p hp := h
  eff_use (Sum.map p.1 id, Sum.elim (fun i => (p.2 i).map Sum.inl) (some ∘ Sum.inr))
  · eff
  · constructor
    · dsimp only [Ctx.snoc]
      rw [Sum.elim_comp_map, hp.1, Function.comp_id]
    · rintro (i | i)
      · change Option.map _ (p.2 (p.1 i)) = _
        rw [hp.2]; rfl
      · rfl

lemma ext_finData :
    Can (CTX0 R A ρ G, EXTENDING G H, finData H.I ⟶ₑ finData G.I) := by
  eff_intro' R A ρ G H +h
  eff_obtain p hp := h
  eff_split
  · eff_intro i j
    eff_via p.1 i = p.1 j
    · eff
    · apply propext
      exact ⟨fun e => Option.some.inj (by rw [← hp.2,e,hp.2]),congrArg _⟩
  · eff_obtain l hl : listAll H.I
    · eff
    eff_use l.filterMap p.2
    · eff
    · exact fun i => List.mem_filterMap.mpr ⟨_,hl _,hp.2 i⟩

/-! ## Weakening -/

lemma wkP :
    Can (SYMB R A ρ G, ALL p, kP G p ⟶ₑ EXTENDING G H, kP H p) := by
  simp only [kP_eq]
  eff_intro' R A ρ G p H +e
  eff_have : finData G.I
  · eff_apply ext_finData R A ρ G H <;> eff
  eff_obtain i hi := e
  eff_split
  · eff_apply Lower.translate _ _ _ (fun x => holds x ρ G.val) _ (reindex i.1)
    · intro x; rw [holds_reindex,hi.1]
    all_goals eff
  · eff_apply Lower.translate _ _ _ (fun x => ¬holds x ρ G.val) _ (reindex i.1)
    · intro x; rw [holds_reindex,hi.1]
    all_goals eff

lemma wkS :
    Can (SYMB R A ρ G, ALL p, kS G p ⟶ₑ EXTENDING G H, kS H p) := by
  simp only [kS_eq]
  eff_intro' R A ρ G p H +e
  eff_have : finData G.I
  · eff_apply ext_finData R A ρ G H <;> eff
  eff_obtain i hi := e
  eff_apply Lower.translate _ _ _ (fun x => seqHolds x ρ G.val) _ (SeqExpr.changeVars i.1)
  · intro x; rw [SeqExpr.holds_changeVars,hi.1]
  all_goals eff

@[scoped effect low] lemma snocP :
    Can (SYMB R A ρ G, ALL p, kP G p ⟶ₑ IDX ι, ALL a : ι → A, kP (G.snoc a) p) := by
  eff_intro' R A ρ G p ι a
  eff_apply wkP R A ρ G <;> eff

@[scoped effect low] lemma snocS :
    Can (SYMB R A ρ G, ALL p, kS G p ⟶ₑ IDX ι, ALL a : ι → A, kS (G.snoc a) p) := by
  eff_intro' R A ρ G p ι a
  eff_apply wkS R A ρ G <;> eff

/-! ## Connectives -/

lemma holdsP :
    Can (SYMB R A ρ G, INPUT e : Expr R G.I, kP G (holds e ρ G.val)) := by
  simp only [kP_eq]
  eff_intro' R A ρ G e
  eff_split <;> eff_apply Lower.singleton _ _ _ e <;> eff

@[scoped effect] lemma trueP :
    Can (SYMB R A ρ G, kP G True) := by
  eff_intro' R A ρ G
  rw [← eq_true (holds_truth ρ G.val)]
  eff [holdsP]

@[scoped effect] lemma falseP :
    Can (SYMB R A ρ G, kP G False) := by
  eff_intro' R A ρ G
  rw [← eq_false (holds_nil ρ G.val)]
  eff [holdsP]

lemma decisionP :
    Can (SYMB R A ρ G, INPUT p : Prop, kP G p) := by
  eff_intro' R A ρ G p
  eff_cases h : p
  · eff
  · rw [eq_true h]; eff
  · rw [eq_false h]; eff

@[scoped effect] lemma andP :
    Can (SYMB R A ρ G, ALL p q, kP G p ⟶ₑ (ALL _ : p, kP G q) ⟶ₑ kP G (p ∧ q)) := by
  simp only [kP_eq]
  eff_intro' R A ρ G p q
  eff_split
  · eff_apply Lower.and _ _ _ PP.conj (holds_conj ρ G.val) <;> eff
  · unfold kHi
    rw [not_and_or]
    eff_apply Lower.or
    · eff
    · eff
    · eff
    · eff_intro hn
      have hp := not_not.mp hn
      eff

@[scoped effect] lemma orP :
    Can (SYMB R A ρ G, ALL p q, kP G p ⟶ₑ (ALL _ : ¬p, kP G q) ⟶ₑ kP G (p ∨ q)) := by
  simp only [kP_eq]
  eff_intro' R A ρ G p q
  eff_split
  · eff_apply Lower.or <;> eff
  · unfold kHi
    rw [not_or]
    eff_apply Lower.and _ _ _ (· ++ ·)
    · intro x y; rw [holds_append,not_or]
    all_goals eff

@[scoped effect] lemma proof_existsP :
    Can (SYMB R A ρ G, ALL (p : Prop) (q : p → Prop), kP G p ⟶ₑ
      (ALL h, kP G (q h)) ⟶ₑ kP G (∃ h, q h)) := by
  eff_intro' R A ρ G p q
  rw [show (∃ h, q h) ↔ p ∧ (∃ h, q h) from ⟨fun e => ⟨e.choose,e⟩, And.right⟩]
  eff_apply andP
  · eff
  · eff_intro h
    rw [show (∃ h, q h) ↔ q h from ⟨fun e => e.choose_spec, fun e => ⟨h,e⟩⟩]
    eff

@[scoped effect] lemma andS :
    Can (SYMB R A ρ G, ALL p q, kS G p ⟶ₑ (ALL _ : p, kS G q) ⟶ₑ kS G (p ∧ q)) := by
  simp only [kS_eq]
  eff_intro' R A ρ G p q
  eff_apply Lower.and _ _ _ (· ++ ·) (SeqExpr.append ρ G.val) <;> eff

@[scoped effect] lemma orS :
    Can (SYMB R A ρ G, ALL p q, kS G p ⟶ₑ (ALL _ : ¬p, kS G q) ⟶ₑ kS G (p ∨ q)) := by
  simp only [kS_eq]
  eff_intro' R A ρ G p q
  eff_apply Lower.or <;> eff

@[scoped effect 200] lemma posS :
    Can (SYMB R A ρ G, ALL p, kP G p ⟶ₑ kS G p) := by
  simp only [kP_eq,kS_eq]
  eff_intro' R A ρ G p
  eff_apply Lower.translate _ _ _ _ _ SeqExpr.pos (SeqExpr.holds_pos ρ G.val) <;> eff

@[scoped effect] lemma negS :
    Can (SYMB R A ρ G, ALL p, kP G p ⟶ₑ kS G (¬p)) := by
  simp only [kP_eq,kS_eq]
  eff_intro' R A ρ G p
  eff_apply Lower.translate _ _ _ _ _ SeqExpr.neg (SeqExpr.holds_neg ρ G.val) <;> eff

@[scoped effect] lemma impS :
    Can (SYMB R A ρ G, ALL (p : Prop) (q : p → Prop), kP G p ⟶ₑ
      (ALL h, kS G (q h)) ⟶ₑ kS G (∀ h, q h)) := by
  eff_intro' R A ρ G p q
  rw [show (∀ h, q h) ↔ (¬p ∨ ∀ h, q h) from
    ⟨Or.inr, fun e h => e.resolve_left (not_not.mpr h) h⟩]
  eff_apply orS
  · eff
  · eff_intro hn
    have h := not_not.mp hn
    rw [show (∀ h, q h) ↔ q h from ⟨fun e => e h,fun e _ => e⟩]
    eff

@[scoped effect] lemma proof_existsS :
    Can (SYMB R A ρ G, ALL (p : Prop) (q : p → Prop), kS G p ⟶ₑ
      (ALL h, kS G (q h)) ⟶ₑ kS G (∃ h, q h)) := by
  eff_intro' R A ρ G p q
  rw [show (∃ h, q h) ↔ p ∧ (∃ h, q h) from ⟨fun e => ⟨e.choose,e⟩, And.right⟩]
  eff_apply andS
  · eff
  · eff_intro h
    rw [show (∃ h, q h) ↔ q h from ⟨fun e => e.choose_spec, fun e => ⟨h,e⟩⟩]
    eff

@[scoped effect] lemma iffS :
    Can (SYMB R A ρ G, ALL (p q : Prop), kP G p ⟶ₑ kP G q ⟶ₑ kS G (p ↔ q)) := by
  simp only [iff_iff_implies_and_implies]
  eff

/-! ## Quantifiers over ring tuples -/

lemma existsP :
    Can (SYMB R A ρ G, FIN ι, ALL p : (ι → A) → Prop,
      (ALL a, kP (G.snoc a) (p a)) ⟶ₑ kP G (∃ a, p a)) := by
  simp only [kP_eq]
  eff_intro' R A ρ G ι +fi p +alg +_ +fg
  have := SyntaxEff.fin_finite fi.can
  have := SyntaxEff.fin_finite fg.can
  eff_obtain n f := can_equiv_fin ι
  · eff
  eff_split
  · eff_apply Lower.exists_ _ _ _ _ (fun a e => holds e ρ (Sum.elim G.val a)) _
      (proj f.symm) (holds_proj ρ G.val f.symm)
    · eff
    · eff
    · eff
    · eff
    · eff_intro a
      eff_apply alg a eff_fst
      · eff
      · eff_change finData (G.I ⊕ ι)
        eff
  · unfold kHi
    rw [not_exists]
    eff_apply Lower.forall_ _ _ _ _ (fun a e => ¬holds e ρ (Sum.elim G.val a)) _
      (fun h => (h G.I ι G.val).translate SeqExpr.neg (fun a => SeqExpr.holds_neg ρ _))
      (fun l => proj f.symm (conjoin l))
    · intro l
      simp [holds_proj,holds_conjoin]
    · eff
    · eff
    · eff
    · eff
    · eff_intro a
      eff_apply alg a eff_snd
      · eff
      · eff_change finData (G.I ⊕ ι)
        eff

lemma forallS :
    Can (SYMB R A ρ G, FIN ι, ALL p : (ι → A) → Prop,
      (ALL a, kS (G.snoc a) (p a)) ⟶ₑ kS G (∀ a, p a)) := by
  simp only [kS_eq]
  eff_intro' R A ρ G ι +fi p +alg +_ +fg
  have := SyntaxEff.fin_finite fi.can
  have := SyntaxEff.fin_finite fg.can
  eff_obtain n f := can_equiv_fin ι
  · eff
  eff_apply Lower.forall_ _ _ _ _ (fun a e => seqHolds e ρ (Sum.elim G.val a)) _
    (fun h => h G.I ι G.val) (fun l => SeqExpr.univ f.symm (SeqExpr.disjoin l))
  · intro l
    simp [SeqExpr.holds_univ,SeqExpr.holds_disjoin]
  · eff
  · eff
  · eff
  · eff
  · eff_intro a
    eff_apply alg a
    · eff
    · eff_change finData (G.I ⊕ ι)
      eff

lemma scalar_existsP :
    Can (SYMB R A ρ G, ALL p : A → Prop, (ALL x, kP (G.push x) (p x)) ⟶ₑ
      kP G (∃ x, p x)) := by
  eff_intro' R A ρ G p +alg
  rw [show (∃ x, p x) ↔ ∃ a : Unit → A, p (a ()) from
    ⟨fun ⟨x,h⟩ => ⟨fun _ => x,h⟩, fun ⟨_,h⟩ => ⟨_,h⟩⟩]
  eff_apply existsP
  · eff
  · eff_intro a
    rw [show a = fun _ => a () from funext fun | () => rfl]
    eff_apply alg (a ())

open Tactic in
theorem viaIff {s : EEnv} {e : EProg} {t : Prop → ETask} {p : Prop}
    (q : Prop) (alg : Runs s e (t q)) (h : q ↔ p) : Runs s e (t p) :=
  (propext h) ▸ alg

/-- For kP/kS (or other tasks ending in a proposition argument),
replace by equivalent proposition. -/
macro &"eff_kvia " q:term : tactic =>
  `(tactic| (eff_start; refine viaIff $q ?_ ?_))

lemma scalar_forallS :
    Can (SYMB R A ρ G, ALL p : A → Prop, (ALL x, kS (G.push x) (p x)) ⟶ₑ
      kS G (∀ x, p x)) := by
  eff_intro' R A ρ G p +alg
  eff_kvia ∀ a : Unit → A, p (a ())
  · eff_apply forallS
    · eff
    · eff_intro a
      rw [show a = fun _ => a () from funext fun | () => rfl]
      eff_apply alg (a ())
  · exact ⟨fun h x => h (fun _ => x),fun h a => h _⟩

end OAI.NumberTheory.Transcendence.Effective.Symbolic
