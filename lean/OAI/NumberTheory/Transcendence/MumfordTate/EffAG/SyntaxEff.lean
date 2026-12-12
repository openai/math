module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Seq
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Poly
public import OAI.NumberTheory.Transcendence.Eff.Determinism

/-! # Effective syntax and validity

Show various syntactic operations are computable.
Validity of a `SeqExpr` (in either theory)
is semidecidable given an enumerable ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.SyntaxEff

open PP Symbolic

/-! ## Formula constructors -/

@[effect] lemma equations :
    Can (RR R, IDX ι, INPUT l, getE (PP.equations l : Expr R ι)) := by
  unfold PP.equations; eff

@[effect] lemma reindex :
    Can (RR R, IDX ι, IDX κ, INPUT (f : κ → ι) (e : Expr R κ),
      getE (PP.reindex f e)) := by
  unfold PP.reindex; eff

@[effect] lemma andClause :
    Can (RR R, IDX ι, INPUT c d : Clause R ι, getE (PP.andClause c d)) := by
  unfold PP.andClause; eff

@[effect] lemma conj :
    Can (RR R, IDX ι, INPUT c d : Expr R ι, getE (PP.conj c d)) := by
  unfold PP.conj; eff

@[effect] lemma truth :
    Can (RR R, IDX ι, getE (PP.truth : Expr R ι)) := by
  unfold PP.truth; eff

@[effect] lemma conjoin :
    Can (RR R, IDX ι, INPUT l : List (Expr R ι), getE (PP.conjoin l)) := by
  unfold PP.conjoin; eff

@[effect] lemma proj :
    Can (RR R, IDX ι, IDX κ, INPUT (n : ℕ) (f : κ ≃ Fin n) (e : Expr R (ι ⊕ κ)),
      getE (PP.proj f e)) := by
  unfold PP.proj PP.projClause; eff

@[effect] lemma imp :
    Can (RR R, IDX ι, INPUT c d : Expr R ι, getE (SeqExpr.imp c d)) := by
  unfold SeqExpr.imp; eff

@[effect] lemma pos :
    Can (RR R, IDX ι, INPUT c : Expr R ι, getE (SeqExpr.pos c)) := by
  unfold SeqExpr.pos; eff

@[effect] lemma neg :
    Can (RR R, IDX ι, INPUT c : Expr R ι, getE (SeqExpr.neg c)) := by
  unfold SeqExpr.neg; eff

@[effect] lemma changeVars :
    Can (RR R, IDX ι, IDX κ, INPUT (f : κ → ι) (e : SeqExpr R κ),
      getE (SeqExpr.changeVars f e)) := by
  unfold SeqExpr.changeVars; eff

@[effect] lemma disjOne :
    Can (RR R, IDX ι, INPUT x y : Sequent R ι, getE (SeqExpr.disjOne x y)) := by
  unfold SeqExpr.disjOne; eff

@[effect] lemma disj :
    Can (RR R, IDX ι, INPUT x y : SeqExpr R ι, getE (SeqExpr.disj x y)) := by
  unfold SeqExpr.disj; eff

@[effect] lemma disjoin :
    Can (RR R, IDX ι, INPUT l : List (SeqExpr R ι), getE (SeqExpr.disjoin l)) := by
  unfold SeqExpr.disjoin; eff

@[effect] lemma univ :
    Can (RR R, IDX ι, IDX κ, INPUT (n : ℕ) (f : κ ≃ Fin n) (e : SeqExpr R (ι ⊕ κ)),
      getE (SeqExpr.univ f e)) := by
  unfold SeqExpr.univ SeqExpr.univOne; eff

/-! ## Validity -/

open Cert

@[effect] lemma req :
    Can (RR A, ringOps A ⟶ₑ getE (@Cert.req A _)) := by
  unfold Cert.req; eff

@[effect] lemma fresh :
    Can (ER A, INPUT (k : ℕ) (p : MvPolynomial ℕ A), semi (Fresh k p)) := by
  unfold Fresh; eff

@[effect] lemma generated :
    Can (RR A, INPUT L : List (MvPolynomial ℕ A), getE (Cert.generated L)) := by
  unfold Cert.generated; eff

@[effect] lemma immediate :
    Can (RR R, ER A, IDX ι,
      INPUT (e : Expr R ι) (ρ : R →+* A) (a : ι → A), INPUT I, semi (Immediate e ρ a I)) := by
  unfold Immediate; eff

@[effect] lemma step :
    Can (RR R, ER A, IDX ι, ALL G : List (MvPolynomial ℕ A) → Prop,
      (INPUT L, semi (G L)) ⟶ₑ
      INPUT (ac : Bool) (e : Expr R ι) (ρ : R →+* A) (a : ι → A), INPUT L, semi (Step ac e ρ a G L)) := by
  unfold Step; eff

@[effect] lemma good :
    Can (RR R, ER A, IDX ι,
      INPUT (ac : Bool) (e : Expr R ι) (ρ : R →+* A) (a : ι → A), INPUT L, semi (Good ac e ρ a L)) := by
  unfold Good; eff

@[effect] lemma system :
    Can (RR R, IDX ι, INPUT c : Clause R ι, getE (Cert.system c)) := by
  unfold Cert.system; eff

@[effect] lemma proves :
    Can (ER R, FIN ι, INPUT (ac : Bool) (e f : Expr R ι), semi (Proves ac e f)) := by
  unfold Proves; eff

lemma ring_countable {R : Type} [CommRing R] [ERep R] (h : Can (enumRing R)) : Countable R :=
  countable_of_enumerate (by eff) (by eff)

lemma fin_finite {ι : Type} [ERep ι] (h : Can (finData ι)) : Finite ι :=
  finite_of_listAll (by eff)

@[effect] lemma valid :
    Can (ER R, FIN ι, INPUT (ac : Bool) (x : SeqExpr R ι), semi (SeqExpr.Valid ac x)) := by
  eff_intro' R +r ι +i ac x
  have := ring_countable r.can
  have := fin_finite i.can
  rw [SeqExpr.valid_iff]
  eff

end OAI.NumberTheory.Transcendence.Effective.SyntaxEff
