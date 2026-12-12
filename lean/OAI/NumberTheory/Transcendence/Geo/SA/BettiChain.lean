module

public import OAI.NumberTheory.Transcendence.Geo.SA.BettiCochain
public import OAI.NumberTheory.Transcendence.Geo.Betti.CellFrame
public import OAI.NumberTheory.Transcendence.Eff.Finsupp

/-! # Effective singular chains

Pairings, operations, cycle tests in effective frames of chains, notably
singular chains on semialgebraic spaces and the corresponding cells.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.BettiEff
open CategoryTheory Opposite Betti

scoped macro "BFrame " Fs:ident+ ", " t:term : term =>
  Fs.foldrM (init := t) fun F t =>
    `(ALL ($F:ident : Frame) [∀ i, ERep (Frame.gen $F i)], $t)


local macro "BEval " F:term:max ppSpace A:term:max ", " t:term : term =>
  `(ALL [∀ i, ERep (Cx.E (Frame.cochain $F $A) i)],
      (INPUT i, getE (@Frame.eval $F $A _ i)) ⟶ₑ $t)

@[effect] lemma liftAddHom :
    Can (ALL (ι : Type*) [ERep ι] (A : Type*) [AddCommMonoid A] [ERep A]
      (B : Type*) [AddCommMonoid B] [ERep B],
      addOps B ⟶ₑ getE (Finsupp.liftAddHom :
        (ι → A →+ B) ≃+ ((ι →₀ A) →+ B))) := by
  eff_intro' ι A B +_
  eff_split
  · eff_intro f
    eff_apply Vector.sparse_lift
    · eff
    · simp only [Finsupp.liftAddHom_apply_single]
      eff
  · eff_intro g i a
    eff_change getE (g (Finsupp.single i a))
    eff

@[effect] lemma adj :
    Can (BFrame F, BCoef A B, BEval F (A →+ B),
      addOps B ⟶ₑ INPUT i, getE (F.adj (i := i) (A := A) (B := B))) := by
  unfold Frame.adj
  eff

@[effect] lemma coeff :
    Can (BFrame F, BCoef A B, ALL i, INPUT g : A →+ B,
      getE (F.coeff (i := i) g)) := by
  unfold Frame.coeff
  eff

@[effect] lemma univ :
    Can (BFrame F, BCoef A, INPUT i, BEval F (A →+ F.gen i →₀ A),
      getE (F.universal A i)) := by
  unfold Frame.universal
  eff


@[effect] lemma boundary :
    Can (BFrame F, BCoef A, INPUT i j, ALL h : i + 1 = j,
      BEval F (A →+ F.gen i →₀ A), cxOps (F.cochain (A →+ F.gen i →₀ A)) ⟶ₑ
      getE (F.boundary (A := A) h)) := by
  unfold Frame.boundary
  eff

@[effect] lemma push :
    Can (BFrame F G, ALL f : F ⟶ G, BCoef A, INPUT i,
      BEval F (A →+ G.gen i →₀ A), BEval G (A →+ G.gen i →₀ A),
      getE (f.pull (A →+ G.gen i →₀ A)) ⟶ₑ getE (f.push (A := A) (i := i))) := by
  unfold Frame.Hom.push
  eff

@[effect] lemma chainEq :
    Can (BFrame F, BCoef A, ALL (i j : ℤ) (h : i + j = 0),
      getE (F.chainEq (A := A) i h)) := by
  eff_intro' F A i j h
  obtain rfl : i = -j := by omega
  eff_split <;> eff_intro (x,h) <;> eff_apply h

@[effect] lemma chain_add :
    Can (BFrame F, BCoef A, addGroupOps A ⟶ₑ ALL i, addGroupOps ((F.chain A).E i)) := by
  eff_intro' F A i
  eff_change addGroupOps (F.gen (-i) →₀ A)
  eff

@[effect] lemma chain_smul :
    Can (BFrame F, BCoef A, ALL (R : Type*) [Ring R] [ERep R] [Module R A],
      smulOps R A ⟶ₑ ALL i, smulOps R ((F.chain A).E i)) := by
  eff_intro' F A R i
  eff_change smulOps R (F.gen (-i) →₀ A)
  eff


@[effect] lemma chain_ops :
    Can (BFrame F, BCoef A,
      (INPUT i j, ALL h : i + 1 = j, getE (F.boundary (A := A) h)) ⟶ₑ
      addGroupOps A ⟶ₑ cxOps (F.chain A)) := by
  eff_intro' F A +_ +_
  eff_split
  · eff
  · eff_intro i j h
    eff_change getE (F.boundary (A := A) (show -j + 1 = -i by omega))
    eff

@[effect] lemma chain_dec :
    Can (BFrame F, BCoef A,
      ALL i, decEqE (F.gen (-i) →₀ A) ⟶ₑ decEqE ((F.chain A).E i)) := by
  eff_intro' F A i +h
  eff_apply h

@[effect] lemma chain_enum :
    Can (BFrame F, BCoef A,
      ALL i, enumerate (F.gen (-i) →₀ A) ⟶ₑ enumerate ((F.chain A).E i)) := by
  eff_intro' F A i +h
  eff_apply h

@[effect] lemma chainPost :
    Can (BFrame F, BCoef A B, INPUT f : A →+ B, getE (F.chainPost f)) := by
  eff_intro' F A B f i
  eff_change getE (F.coeff (i := -i) f)
  eff

@[effect] lemma chainMap :
    Can (BFrame F G, ALL f : F ⟶ G, BCoef A,
      (INPUT i, getE (f.push (i := i) (A := A))) ⟶ₑ getE (f.chainMap A)) := by
  eff_intro' F G f A i
  eff_change getE (f.push (i := -i) (A := A))
  eff


@[effect] lemma pair :
    Can (BFrame F, BCoef A B C, BEval F A,
      addOps C ⟶ₑ INPUT (p : A →+ B →+ C) (i : ℤ), getE (F.pair (i := i) p)) := by
  eff_intro' F A B C p i x
  eff_apply Vector.sparse_lift
  · eff
  · simp only [Frame.pair_single]
    eff

@[effect] lemma isCycle :
    Can (BFrame F, BCoef A, INPUT i, getE (F.boundary (A := A) (sub_add_cancel i 1)) ⟶ₑ
      decEqE (F.gen (i - 1) →₀ A) ⟶ₑ INPUT c : F.gen i →₀ A, getE (F.IsCycle c)) := by
  unfold Frame.IsCycle
  eff

@[effect] lemma cycleClass :
    Can (BFrame F, BCoef A, ALL (i j : ℤ) (h : i + j = 0),
      INPUT c : F.gen i →₀ A, ALL _ : F.IsCycle c, getE (F.cycleClass h c)) := by
  eff_intro' F A i j h c hc
  eff_use (F.chainEq i h).symm c
  · eff
  · exact ⟨(F.cycle_chainEq_symm h c).mpr hc, rfl⟩

@[effect] lemma cycleEval_cycle :
    Can (BFrame F, BCoef A B C, BEval F A, addOps C ⟶ₑ
      INPUT (p : A →+ B →+ C) (i : ℤ) (c : F.gen i →₀ B),
      ALL _ : F.IsCycle c, getE (F.cycleEval p c)) := by
  eff_intro' F A B C p i c hc (a,ha)
  eff_obtain x hx := ha
  rw [← hx.2, Frame.cycleEval_cl _ _ hc hx.1]
  eff


@[effect low] lemma cycleEval :
    Can (BFrame F, BCoef A B C, BEval F A, addOps C ⟶ₑ
      INPUT (p : A →+ B →+ C) (i : ℤ) (c : F.gen i →₀ B),
      getE (F.IsCycle c) ⟶ₑ getE (F.cycleEval p c)) := by
  eff_intro' F A B C p i c +_
  eff_cases hc : F.IsCycle c
  · eff
  · eff
  · rw [Frame.cycleEval, dite_eq_right hc]
    eff

@[effect] lemma pairH :
    Can (BFrame F, BCoef A B C, BEval F A, addOps C ⟶ₑ
      INPUT (p : A →+ B →+ C) (i : ℤ), ALL (j : ℤ) (h : i + j = 0),
      getE (F.pairH p h)) := by
  eff_intro' F A B C p i j h a (b,hb)
  eff_obtain c hc := hb
  rw [← hc.2, Frame.pairH_cl_right _ _ _ _ hc.1]
  have := (F.isCycle_chainEq h c).mpr hc.1
  eff


@[effect] lemma hom_smul :
    Can (ALL (R : Type*) [Semiring R] [ERep R] (A : Type*) [AddCommMonoid A] [ERep A]
      [Module R A], smulOps R A ⟶ₑ getE (AddMonoidHom.smul : R →+ A →+ A)) := by
  eff_intro' R A +h
  eff_apply h

@[effect] lemma hom_flip :
    Can (ALL (A : Type*) (B : Type*) (C : Type*)
      [AddZeroClass A] [AddZeroClass B] [AddCommMonoid C] [ERep A] [ERep B] [ERep C],
      INPUT p : A →+ B →+ C, getE p.flip) := by
  eff_intro' A B C (p,h) y x
  eff_apply h x y <;> eff

@[effect] lemma evalL :
    Can (BFrame F, BCoef A, BEval F A,
      ALL (R : Type) [CommRing R] [Module R A]
        [(F.cochain A).Scalar R] [F.Compatible R A] [ERep R],
      addOps A ⟶ₑ smulOps R A ⟶ₑ INPUT i,
      getE (F.evalL (A := A) (i := i) R) ∧ₑ
      ALL (j : ℤ) (h : i + j = 0), getE (F.evalH (A := A) R h)) := by
  eff_intro' F A R i
  eff_split
  · eff_intro x c
    rw [Frame.evalL_def]
    eff
  · eff_intro j h a b
    rw [Frame.evalH_def]
    eff

@[effect] lemma hom_mul :
    Can (ALL (R : Type*) [NonUnitalNonAssocSemiring R] [ERep R],
      getE (fun x y : R => x * y) ⟶ₑ getE (AddMonoidHom.mul : R →+ R →+ R)) := by
  eff_intro' R +h
  eff_apply h

/-! ## Simplicial chains -/


open Simplicial

scoped instance (priority := low) repSimplex (K : SSet.{0}) (n : ℕ) [ERep (SS.Gen K n)] :
    ERep (K _⦋n⦌) :=
  (inferInstance : ERep (SS.Gen K n))

@[effect] lemma ss_gen :
    Can (BSS K, ALL n i h, getE (SS.gen (K := K) (i := i) n h)) := by
  eff_intro' K n i h
  subst i
  eff_split <;> eff_intro (x,h) <;> eff_apply h

@[effect] lemma ss_genEval :
    Can (BSS K, BCoef A, ALL i, getE (SS.genEval (K := K) (A := A) (i := i))) := by
  eff_intro' K A i
  eff_split <;> eff_intro (x,h) <;> eff_apply h

example :
    Can (BSS K, BCoef A, ALL i, getE ((SS.frame K).eval (A := A) (i := i))) := by eff

@[effect] lemma ss_eval :
    Can (BSS K, BCoef A, ALL n i h, getE (SS.eval (K := K) (A := A) (i := i) n h)) := by
  eff_intro' K A n i h
  subst i
  eff_split <;> eff_intro (x,h) <;> eff_apply h

@[effect] lemma ss_mk :
    Can (BSS K, BCoef A, ALL n i h, getE (SS.mk (K := K) (A := A) (i := i) n h)) := by
  eff_intro' K A n i h s
  eff_change getE (Finsupp.singleAddHom (M := A)
    (SS.gen n (i := -i) (by omega) s))
  eff


@[effect] lemma ss_push :
    Can (BSS K L, ALL f : K ⟶ L, (INPUT i, getE (SS.Gen.map (i := i) f)) ⟶ₑ
      BCoef A, getE (SS.push A f)) := by
  unfold SS.push
  eff

@[effect low] lemma ss_simplex_dec :
    Can (BSS K, ALL n, decEqE (SS.Gen K (n : ℕ)) ⟶ₑ decEqE (K _⦋n⦌)) := by
  eff_intro' K n +h
  eff_apply h

@[effect low] lemma ss_simplex_enum :
    Can (BSS K, ALL n, enumerate (SS.Gen K (n : ℕ)) ⟶ₑ enumerate (K _⦋n⦌)) := by
  eff_intro' K n +h
  eff_apply h

/-- Regard a singular simplex as a continuous map. -/
def simplexEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    sing X _⦋n⦌ ≃ C(simplex n,X) := .refl _

@[effect] lemma simplexEquiv_eff :
    Can (BSpace X, ALL n, getE (simplexEquiv X n)) := by
  eff_intro' X n
  eff_split <;> eff_intro (x,h) <;> eff_apply h

@[effect] lemma sing_gen :
    Can (BSpace X, ALL n i h, getE (Betti.gen (X := X) (i := i) n h)) := by
  eff_intro' X n i h
  subst i
  eff_split <;> eff_intro (x,h) <;> eff_apply h

@[effect] lemma sing_chainGen :
    Can (BSpace X, BCoef A, ALL n i h,
      getE (chainGen (X := X) (A := A) (i := i) n h)) := by
  eff_intro' X A n i h
  eff_change getE (SS.mk (K := sing X) (A := A) n h)
  eff


@[effect] lemma sing_frameMap [ESABase] :
    Can (BSpace X Y, INPUT f : C(X,Y), BCoef A,
      getE ((frameMap f).pull A)) := by
  simp only [frameMap_pull]
  eff

@[effect] lemma sing_push [ESABase] :
    Can (BSpace X Y, INPUT f : C(X,Y), BCoef A, getE (Betti.push A f)) := by
  eff_intro' X Y f A
  eff_change getE ((frameMap f).chainMap A)
  eff

@[effect] lemma ss_frameOps :
    Can (BSS K, (INPUT n i, getE (@faceGen K n i)) ⟶ₑ BCoef A,
      addGroupOps A ⟶ₑ cxOps ((SS.frame K).cochain A)) := cochain_ops

example [ESABase] :
    Can (BSpace X, BCoef A, saEq X ⟶ₑ addGroupOps A ⟶ₑ decEqE A ⟶ₑ
      cxOps (chain A X) ∧ₑ INPUT i, decEqE ((chain A X).E i)) := by eff

/-! ## Cell generators -/

section
variable {C : Type*} [Category* C] (X : Cell C) (K : C ⥤ SSet.{0}) (n : ℤ)

def cellEquiv : SS.CellGen X K n ≃
    { t : (Σ i, Σ q, K.obj (X.X i) _⦋q⦌) // X.deg t.1 + t.2.1 = n } where
  toFun g := ⟨⟨g.i,g.q,g.s⟩,g.h⟩
  invFun z := ⟨z.val.1,z.val.2.1,z.property,z.val.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance repCellGen [ERep X.ι] [∀ i k, ERep (SS.Gen (K.obj (X.X i)) k)] :
    ERep (SS.CellGen X K n) :=
  ⟨fun g => getE g.i ∧ₑ getE g.q ∧ₑ getE g.s⟩
end

local macro "BCGen " C:ident ppSpace X:ident ppSpace K:ident ", " t:term : term =>
  `(ALL ($C:ident : Type*) [Category* $C] ($X:ident : Cell $C) ($K:ident : $C ⥤ SSet.{0})
    [ERep (Cell.ι $X)] [∀ i k, ERep (SS.Gen (Functor.obj $K (Cell.X $X i)) k)], $t)

@[effect] lemma gen_mk :
    Can (BCGen C X K, ALL n, INPUT i q, ALL h, INPUT s,
      getE (⟨i,q,h,s⟩ : SS.CellGen X K n)) := by
  eff_intro' C X K n i q h s
  eff_change getE i ∧ₑ getE q ∧ₑ getE s
  eff


@[effect] lemma gen_proj :
    Can (BCGen C X K, ALL n, INPUT g : SS.CellGen X K n,
      getE g.i ∧ₑ getE g.q ∧ₑ getE g.s) := by
  eff_intro' C X K n (g,h)
  eff_apply h

@[effect] lemma cellEquiv_eff :
    Can (BCGen C X K, ALL n, getE (cellEquiv X K n)) := by
  eff_intro' C X K n
  eff_split <;> eff_intro (x,h) <;> eff_apply h

@[effect] lemma gen_dec :
    Can (BCGen C X K, decEqE X.ι ⟶ₑ
      (INPUT i q, decEqE (K.obj (X.X i) _⦋q⦌)) ⟶ₑ
      ALL n, decEqE (SS.CellGen X K n)) := by
  eff_intro' C X K n x y
  rw [← (cellEquiv X K n).injective.eq_iff]
  eff

@[effect] lemma gen_enum :
    Can (BCGen C X K, enumerate X.ι ⟶ₑ getE X.deg ⟶ₑ
      (INPUT i q, enumerate (K.obj (X.X i) _⦋q⦌)) ⟶ₑ
      INPUT n, enumerate (SS.CellGen X K n)) := by
  eff_intro' C X K n
  eff_apply can_enum_surj _ _ (cellEquiv X K n).symm (Equiv.surjective _) <;> eff

@[effect] lemma cellMk :
    Can (BCGen C X K, getE X.deg ⟶ₑ BCoef A, getE (SS.cellMk (R := A) X K)) := by
  unfold SS.cellMk
  eff


@[effect] lemma evalCell :
    Can (BCGen C X K, BCoef A, ALL n, getE (@SS.evalCell C _ X K A _ n)) := by
  unfold SS.evalCell
  eff

@[effect] lemma cellGenEval :
    Can (BCGen C X K, getE X.deg ⟶ₑ BCoef A, getE (0 : A) ⟶ₑ
      INPUT n, getE (@SS.cellGenEval C _ X K A _ n)) := by
  eff_intro' C X K A n
  eff_split
  · eff_intro x g
    eff_change getE (SS.evalCell x g.i g.q g.s)
    eff
  · eff_intro f i k
    eff_destruct! k with [q] [q]
    · eff_intro s
      let s' : K.obj (X.X i) _⦋q⦌ := s
      eff_have : getE s'
      · eff_change getE s
        eff
      eff_change getE (SS.evalCell (SS.ofCellFun f) i q s')
      eff_cases h : X.deg i + q = n
      · eff
      · rw [SS.evalCell_ofCellFun _ _ h]
        eff
      · rw [SS.evalCell_of_ne _ _ _ h]
        eff
    · eff_intro s
      eff_abort
      exact isEmptyElim s

@[effect low] lemma cellFrame_ops :
    Can (BCGen C X K, BCoef A,
      finData X.ι ⟶ₑ getE X.deg ⟶ₑ
      (INPUT i, cxOps (SS.cochain A (K.obj (X.X i)))) ⟶ₑ
      (INPUT i j, getE (ZArrow.act (SS.via K A) (X.d i j))) ⟶ₑ
      cxOps ((SS.cellFrame X K).cochain A)) := by
  eff_intro' C X K A +_ +_ +h +_
  eff_apply CochainEff.ops C (SS.via K A) X
  · eff
  · eff
  · eff_apply h
  · eff

@[effect] lemma cellSing_ops [ESABase] [FreeAbAPI] :
    Can (BDiag C F, BCell C F X, finData X.ι ⟶ₑ getE X.deg ⟶ₑ
      (INPUT i j, esaZ F (X.d i j)) ⟶ₑ BCoef A, addGroupOps A ⟶ₑ
      cxOps ((SS.cellFrame X (singDiagram F)).cochain A)) := by
  eff_intro' C F X A +_
  eff_change cxOps (X.CS F A)
  eff

@[effect 1100] lemma cellSing_boundary [ESABase] [FreeAbAPI] :
    Can (BDiag C F, BCell C F X, finData X.ι ⟶ₑ getE X.deg ⟶ₑ
      (INPUT i j, esaZ F (X.d i j)) ⟶ₑ BCoef A, addGroupOps A ⟶ₑ
      INPUT i j, ALL h : i + 1 = j,
      getE ((SS.cellFrame X (singDiagram F)).boundary (A := A) h)) := by eff

@[effect 1100] lemma cellSing_dec [ESABase] :
    Can (BDiag C F, BCell C F X, decEqE X.ι ⟶ₑ
      (INPUT i, saEq (F.obj (X.X i))) ⟶ₑ
      ALL n, decEqE (SS.CellGen X (singDiagram F) n) ∧ₑ
        decEqE ((SS.cellFrame X (singDiagram F)).gen n)) := by eff

example [ESABase] [FreeAbAPI] :
    Can (BDiag C F, ESING C F X, BCoef A, addGroupOps A ⟶ₑ decEqE A ⟶ₑ
      cxOps ((SS.cellFrame X (singDiagram F)).chain A) ∧ₑ
      INPUT i, decEqE (((SS.cellFrame X (singDiagram F)).chain A).E i)) := by eff

/-- Regard a singular simplex as a continuous map. -/
def singSimplex {C : Type*} [Category* C] (F : C ⥤ TopCat.{0}) (Y : C) (q : ℕ) :
    (singDiagram F).obj Y _⦋q⦌ ≃ C(simplex q, F.obj Y) := .refl _

@[effect] lemma singSimplex_eff :
    Can (BDiag C F, ALL (Y : C) [SACode (F.obj Y)] (q : ℕ), getE (singSimplex F Y q)) := by
  eff_intro' C F Y q
  eff_split <;> eff_intro (x,h) <;> eff_apply h

@[effect] lemma cellNat_map :
    Can (BCGen C X K, ALL (L : C ⥤ SSet.{0})
      [∀ i k, ERep (SS.Gen (L.obj (X.X i)) k)] (f : K ⟶ L),
      (INPUT i q,
        getE (fun s : K.obj (X.X i) _⦋q⦌ => (f.app (X.X i)).app _ s)) ⟶ₑ
      ALL n, getE (SS.CellGen.map (A := X) (n := n) f)) := by
  unfold SS.CellGen.map
  eff

@[effect 1100] lemma cellNat_push :
    Can (BCGen C X K, ALL (L : C ⥤ SSet.{0})
      [∀ i k, ERep (SS.Gen (L.obj (X.X i)) k)] (f : K ⟶ L) (n : ℤ),
      getE (SS.CellGen.map (A := X) (n := n) f) ⟶ₑ BCoef A,
        getE ((SS.cellNat X f).push (A := A) (i := n))) := by
  eff_intro' C X K L f n A c
  rw [SS.cellNat_push]
  eff


@[effect low] lemma ss_gen_map :
    Can (BSS K L, ALL f : K ⟶ L,
      (INPUT q, getE (fun s : K _⦋q⦌ => f.app _ s)) ⟶ₑ
      INPUT i, getE (SS.Gen.map (i := i) f)) := by
  eff_intro' K L f +h i
  eff_destruct! i with [q] [q]
  · eff_apply h q
    eff
  · eff_intro s
    eff_abort
    exact isEmptyElim s

@[effect low] lemma ss_via_obj_ops :
    Can (ALL (C : Type*) [Category* C] (K : C ⥤ SSet.{0}) (Y : Cᵒᵖ)
      [∀ k, ERep (SS.Gen (K.obj Y.unop) k)],
      (INPUT n i, getE (@faceGen (K.obj Y.unop) n i)) ⟶ₑ
      BCoef A, addGroupOps A ⟶ₑ cxOps ((SS.via K A).obj Y)) := by
  eff_intro' C K Y A +_
  eff_change cxOps (SS.cochain A (K.obj Y.unop))
  eff

@[effect] lemma singDiagram_face [ESABase] :
    Can (BDiag C F, ALL (Y : C) [SACode (F.obj Y)],
      INPUT n i, getE (@faceGen ((singDiagram F).obj Y) n i)) := by
  eff_intro' C F Y
  eff_apply gen_face (F.obj Y)

@[effect] lemma ss_viaPull :
    Can (ALL (C : Type*) [Category* C] (K L : C ⥤ SSet.{0}) (f : K ⟶ L) (Y : Cᵒᵖ)
      [∀ k, ERep (SS.Gen (K.obj Y.unop) k)] [∀ k, ERep (SS.Gen (L.obj Y.unop) k)],
      (INPUT i, getE (SS.Gen.map (i := i) (f.app Y.unop))) ⟶ₑ
      BCoef A, getE ((SS.viaPull A f).app Y)) := by
  eff_intro' C K L f Y A
  eff_change getE (SS.pull A (f.app Y.unop))
  eff

@[effect] lemma ss_viaPost :
    Can (ALL (C : Type*) [Category* C] (K : C ⥤ SSet.{0}) (Y : Cᵒᵖ)
      [∀ k, ERep (SS.Gen (K.obj Y.unop) k)],
      BCoef A B, INPUT f : A →+ B, getE ((SS.viaPost K f).app Y)) := by
  eff_intro' C K Y A B f
  eff_change getE (SS.post (K.obj Y.unop) f)
  eff

@[effect] lemma cellNat_pull :
    Can (BCGen C X K, ALL (L : C ⥤ SSet.{0})
      [∀ i k, ERep (SS.Gen (L.obj (X.X i)) k)] (f : K ⟶ L),
      (INPUT i k, getE (SS.Gen.map (i := k) (f.app (X.X i)))) ⟶ₑ
      BCoef A, getE ((SS.cellNat X f).pull A)) := by
  simp only [SS.cellNat_pull]
  eff


@[effect] lemma cellMap_pull :
    Can (BCGen C X K, ALL (Y : Cell C) [ERep Y.ι]
      [∀ i k, ERep (SS.Gen (K.obj (Y.X i)) k)] (f : X ⟶ Y),
      BCoef A, getE (Cell.pull (SS.via K A) f) ⟶ₑ
      getE ((SS.cellMap K f).pull A)) := by
  simp only [SS.cellMap_pull]
  eff

@[effect 1100] lemma cellSing_push [ESABase] [FreeAbAPI] :
    Can (BDiag C F, BCell C F X Y,
      finData Y.ι ⟶ₑ getE X.deg ⟶ₑ getE Y.deg ⟶ₑ
      ALL f : X ⟶ Y, cellSAMap F f ⟶ₑ
      BCoef A, addGroupOps A ⟶ₑ INPUT n,
      getE ((SS.cellMap (singDiagram F) f).push (A := A) (i := n))) := by eff

/-! ### Examples -/

example [ESABase] [FreeAbAPI] :
    Can (BDiag C F, ESING C F X, INPUT n,
      INPUT c : SS.CellGen X (singDiagram F) n →₀ ℚ,
      getE ((SS.cellFrame X (singDiagram F)).cycleEval AddMonoidHom.mul c)) := by eff


example :
    Can (BDiag C F, BCell C F X, getE X.deg ⟶ₑ
      INPUT (n : ℤ) (i : X.ι) (q : ℕ) (s : C(simplex q, F.obj (X.X i))),
      getE (SS.cellMk X (singDiagram F) n i q ((singSimplex F _ _).symm s) (1 : ℚ))) := by eff

end OAI.NumberTheory.Transcendence.Effective.BettiEff
