module

public import OAI.NumberTheory.Transcendence.Geo.SA.FrameSA
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-! # Effective perfection by dévissage

Suppose we have a cell, and a realization in simplicial sets.
We show: given effective presentation and perfection at each term,
plus effective action of the differential, we also have effective
perfection for the cell. We use the short exact sequence of peeling
off a top term.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.FramePerf
open CategoryTheory Opposite Betti Frame
open scoped BettiEff

variable {C : Type*} [Category* C] (X : Cell C) (K : C ⥤ SSet.{0})

abbrev TermReps := ∀ i n, ERep (SS.Gen (K.obj (X.X i)) n)

instance repsCell [ERep X.ι] [TermReps X K] : CoReps (SS.cellFrame X K) :=
  ⟨fun A _ _ n => repCellCoh X (SS.via K A) n⟩

def termData [ERep X.ι] [TermReps X K] : ETask :=
  finData X.ι ∧ₑ getE X.deg ∧ₑ
  (INPUT i,
    frData (SS.frame (K.obj (X.X i))) ∧ₑ model (SS.frame (K.obj (X.X i)))) ∧ₑ
  (BCoef A, addGroupOps A ⟶ₑ
    INPUT i j, getE (ZArrow.act (SS.via K A) (X.d i j)))

scoped macro "KCell " C:ident ppSpace K:ident ppSpace X:ident ", " t:term : term =>
  `(ALL ($C:ident : Type*) [Category* $C] ($K:ident : $C ⥤ SSet.{0})
    ($X:ident : Cell $C) [ERep (Cell.ι $X)] [TermReps $X $K],
    termData $X $K ⟶ₑ $t)

lemma cell_bound :
    Can (ALL (C : Type*) [Category* C] (X : Cell C) (K : C ⥤ SSet.{0}) [ERep X.ι],
      finData X.ι ⟶ₑ getE X.deg ⟶ₑ frBound (SS.cellFrame X K)) := by
  eff_intro' C X K +_ +_
  eff_obtain b hb : FIND b : ℤ, ∀ i, b ≤ X.deg i
  · eff_search
    · obtain ⟨b,hb⟩ := (Set.finite_range X.deg).bddBelow
      exact ⟨b,fun i => hb ⟨i,rfl⟩⟩
    · eff
    · eff
  eff_use b
  · eff
  · intro n g
    exact (hb g.i).trans (by have := g.h; omega)

@[scoped effect low] lemma term_data :
    Can (KCell C K X, frData (SS.cellFrame X K)) := by
  eff_intro' C K X +data
  eff_split
  · eff_intro' A +_
    eff_split
    · eff_apply BettiEff.cellFrame_ops
      · eff
      · eff
      · eff_intro i
        eff_change cxOps ((SS.frame (K.obj (X.X i))).cochain A)
        eff
      · eff
    · eff_intro n
      eff_change getE (@SS.cellGenEval _ _ X K A _ n)
      eff
  eff_split
  · eff_intro n
    eff_change enumerate (SS.CellGen X K n) ∧ₑ decEqE (SS.CellGen X K n)
    eff
  eff_apply cell_bound <;> eff

section
variable [Subsingleton X.ι] (i : X.ι)

def toTerm (P : Cᵒᵖ ⥤ Cx) : X.coh P ⟶ₖ (P.obj (op (X.X i))).shift (-X.deg i) where
  f n := X.ev P n i (n + -X.deg i)
  comm {m n} h x := by
    have hd : ∀ j, X.d i j = 0 := by
      intro j
      apply X.d_deg
      rw [Subsingleton.elim i j]
      omega
    change Cx.sign (-X.deg i) • (P.obj _).d (by omega) (x.val i _) =
      ((X.coh P).d h x).val i (n + -X.deg i)
    rw [Cell.val_d' h x i (show m + -X.deg i + 1 = n + -X.deg i by omega)]
    simp [hd]

def oneMap : shift (SS.frame (K.obj (X.X i))) (-X.deg i) ⟶ SS.cellFrame X K where
  pull A _ := toTerm X i (SS.via K A)
  naturality _ := rfl

lemma weak_oneMap : Weak (oneMap X K i) := by
  intro A _
  apply Cx.Hom.qiso_of_bijective
  intro n
  let : Unique X.ι := ⟨⟨i⟩, fun _ => Subsingleton.elim ..⟩
  exact ((X.cohEEquiv (SS.via K A) n).toEquiv.trans (Equiv.piUnique _)).bijective

end

lemma model_one :
    Can (KCell C K X, ALL [Subsingleton X.ι], INPUT _ : X.ι,
      model (SS.cellFrame X K)) := by
  eff_intro' C K X i
  eff_apply perf_right _ _ (oneMap X K i) (weak_oneMap X K i)
  · eff
  · eff
  · eff_intro' A n
    eff_change getE (X.ev (SS.via K A) n i (n + -X.deg i))
    eff
  · eff_apply perf_shift <;> eff

lemma model_zero :
    Can (KCell C K X, ALL [IsEmpty X.ι], model (SS.cellFrame X K)) := by
  eff_intro' C K X +_
  eff_apply perf_self
  · eff
  eff_intro n
  eff_have := term_data C K X
  · eff
  eff_split
  · eff
  · have : IsEmpty ((SS.cellFrame X K).gen n) := ⟨fun g => isEmptyElim g.i⟩
    eff_apply can_listAll_empty_type

local macro "Cut " X:term:max ppSpace c:ident ", " t:term : term =>
  `(ALL $c:ident : Cell.Cut $X, getE (Cell.Cut.keep $c) ⟶ₑ $t)

variable {X} (cut : X.Cut)
local instance [ERep X.ι] : ERep cut.low.ι := (inferInstance : ERep cut.Lo)
local instance [ERep X.ι] : ERep cut.high.ι := (inferInstance : ERep cut.Hi)
local instance [h : TermReps X K] : TermReps cut.low K := fun i n => h i.val n
local instance [h : TermReps X K] : TermReps cut.high K := fun i n => h i.val n


lemma term_low :
    Can (KCell C K X, Cut X c, termData c.low K) := by
  eff_intro' C K X c +_
  eff_split
  · eff_change finData {i // c.keep i}
    eff
  eff_split
  · eff_change getE (fun i : {i // c.keep i} => X.deg i.val)
    eff
  eff_split
  · eff_intro i
    eff_change frData (SS.frame (K.obj (X.X i.val))) ∧ₑ model (SS.frame (K.obj (X.X i.val)))
    eff
  · eff_intro' A i j
    eff_change getE (ZArrow.act (SS.via K A) (X.d i.val j.val))
    eff

lemma term_high :
    Can (KCell C K X, Cut X c, termData c.high K) := by
  eff_intro' C K X c +_
  eff_split
  · eff_change finData {i // ¬ c.keep i}
    eff
  eff_split
  · eff_change getE (fun i : {i // ¬ c.keep i} => X.deg i.val)
    eff
  eff_split
  · eff_intro i
    eff_change frData (SS.frame (K.obj (X.X i.val))) ∧ₑ model (SS.frame (K.obj (X.X i.val)))
    eff
  · eff_intro' A i j
    eff_change getE (ZArrow.act (SS.via K A) (X.d i.val j.val))
    eff

lemma cut_incl :
    Can (KCell C K X, Cut X c, frMap (SS.cellMap K c.incl)) := by
  eff_intro' C K X c A +_
  rw [SS.cellMap_pull]
  eff_intro n x i q
  rw [Cell.Cut.val_pull_incl]
  eff

lemma cut_proj :
    Can (KCell C K X, Cut X c, frMap (SS.cellMap K c.proj)) := by
  eff_intro' C K X c A +_
  rw [SS.cellMap_pull]
  eff_intro n x i q
  eff_cases hi : c.keep i
  · eff
  · rw [Cell.Cut.val_pull_proj_lo c _ x ⟨i,hi⟩]
    eff_change getE (0 : ((SS.frame (K.obj (X.X i))).cochain A).E q)
    eff
  · rw [Cell.Cut.val_pull_proj_hi c _ x ⟨i,hi⟩]
    eff

lemma model_card :
    Can (INPUT n : ℕ, KCell C K X, ALL _ : Fintype.card X.ι = n, model (SS.cellFrame X K)) := by
  eff_apply can_nat_induction
  · eff_intro' C K X h
    have : IsEmpty X.ι := Fintype.card_eq_zero_iff.mp h
    eff_apply model_zero
    eff
  eff_intro' n +ih C K X h
  have : Nonempty X.ι := Fintype.card_pos_iff.mp (by omega)
  eff_obtain i hi : FIND i, X.TopDegree i
  · eff_search
    · exact X.topDegree_exists
    · eff
    · unfold Cell.TopDegree
      eff
  let c := X.peel i hi
  eff_have : getE c.keep
  · eff_change getE (fun j => j ≠ i)
    eff
  eff_have := term_low C K X c
  · eff
  · eff
  eff_have := term_high C K X c
  · eff
  · eff
  have exactSeq : Exact (SS.cellMap K c.incl) (SS.cellMap K c.proj) :=
    fun _ _ => c.shortExact _
  eff_apply perf_exact _ _ _ _ _ exactSeq
  · eff
  · eff
  · eff
  · eff_apply cut_incl <;> eff
  · eff_apply cut_proj <;> eff
  · eff_apply ih C K c.low (Nat.succ.inj ((X.card_peel i hi).trans h))
    eff
  · have : Subsingleton c.high.ι := X.subsingleton_tip i hi
    eff_apply model_one C K c.high (X.tip i hi)
    · eff
    · eff_change getE i
      eff

lemma model_cell :
    Can (KCell C K X, model (SS.cellFrame X K)) := by
  eff_intro' C K X +_
  eff_apply model_card _ C K X rfl <;> eff

end OAI.NumberTheory.Transcendence.Effective.FramePerf
