module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DLStructure
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Award
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ReadsAct
public import OAI.NumberTheory.Langlands.WireSys.ArithModel.ModelPair

/-!
# Products: degree, optimization and sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

/-- The degree restricted to a particular tuple of stages. -/
def stageD (L : J → T.Level) (y : J) (p : (T.stages L).sys.pred X) : EReal :=
  T.d y p.val

/-- Conclusions of dl:section at a stage, for an activation
(`Lens`). In particular these apply for any simultaneous active
realization by restriction. -/
structure LensSections (L : J → T.Level) (y : J)
    (e : Venue (T.stages L).sys) : Prop where
  mapped : (T.map e.base e.m).Valid
  degree {X : B.R.N} (p : (T.stages L).sys.pred X) :
    (e.F.bundle X).d (e.cut p) = T.d y p.val
  clear {X : B.R.N} (p : (T.stages L).sys.pred X) :
    (e.F.bundle X).Clear (e.cut p) ↔ (T.const y).mem p.val
  regular : e.model.Regular
  optimize {X : B.R.N} (a b : (T.stages L).sys.pred X)
    (hab : a ≤ b) (ha : stageD L y a ≠ ⊥) (w : ℝ) (τ : CutTilt ((T.stages L).sys.pred X)) :
    ∃ lo hi, Extremes (stageD L y) a b w τ lo hi ∧
      Extremes (e.F.bundle X).d (e.cut a) (e.cut b) w (τ.refMap e.cut)
        (e.cut lo) (e.cut hi)
  forward (A : Mark (L y)) :
    ((L y).map e.base e.m).IsTape ((L y).forwardLabel e.base e.m A.label)
  sections (A : Mark (L y)) {X : B.R.N} {w : ℝ} (hw : 0 ≤ w)
      (p : (T.stages L).sys.pred X) :
    ∃ q, A.Reads hw p q ∧ (T.const y).mem q.val ∧
      e.model.pair X (A.wire hw) q = (e.lifted A.label).source.sections
        ((L y).forward e.base e.m) w _ (e.cut p)

/-- Read with `DLStructure` and `Mark.Reads.act`. -/
structure DLSections (T : Tower B) : Prop where
  marks (M : T.Level) : Nonempty (Mark M)
  lens {J : Type} [Finite J] (L : J → T.Level) (y : J) (r : T.Active y) [r.Valid] :
    Lens L y (r.venue L)
  sections {J : Type} [Finite J] (L : J → T.Level) (y : J)
      (e : Venue (T.stages L).sys) (he : Lens L y e) : LensSections L y e

variable [T.ProductLaws] (L : J → T.Level) (y : J)

theorem stageD_bot :
    stageD L y (X := X) ⊥ = 0 :=
  T.d_eq_zero.mpr (T.const y).bot

theorem time_iff_const (p : (T.prod J).pred X) :
    (∀ t, T.actAt y (t,1) p = p) ↔ (T.const y).mem p :=
  ⟨fun h => (T.fixed_iff (z := (Multiplicative.ofAdd (1 : ℝ),1)) (one_ne_zero (α := ℝ))).mp (h _),
   fun h _ => T.mem_const.mp h _⟩

theorem at_stage_const (i : I ↪ J) (hi : ∀ j, j ∈ Set.range i ↔ j ≠ y) (p : (T.prod J).pred X) :
    (T.stages L).mem p ∧ (T.const y).mem p ↔
    ∃ q, (T.stages (L ∘ i)).mem q ∧ T.reindex i q = p := by
  rw [← T.reindex_range_eq_const i y hi]
  constructor
  · rintro ⟨hp,q,rfl⟩
    exact ⟨q,(T.reindex_mem_stages ..).mp hp,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨(T.reindex_mem_stages ..).mpr hq,q,rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
