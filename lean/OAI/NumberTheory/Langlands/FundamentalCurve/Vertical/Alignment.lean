module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Move.MoveRepaid

/-!
# Strength criterion towards active realizations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {x : I} {y : J} {X Y : B.R.N}
    (m : Move T x y)

variable [Spectrum T] [T.ProductLaws]
    {S : T.Screen x} [S.R.Coherent] {L : T.Level} {a : Mode}
    {line : Label x L a → S.R.UnitForm}
    (hs : S.Shows L) (hg : S.F.ExprGenerates line)

include hs hg

theorem aligned {e : T.Active y} [e.Valid] [e.R.Coherent]
    (d : e.Diagonal) [d.Good] (f : BasedMap S.F e.F) (hc : f.CutExact)
    (cut : ∀ {X} (p : (S.bundle X).Cut), f.cut p = e.cut (m.emb (S.see p)))
    (lin : ∀ i, f.unitForm (line i) = witnessLine d (m.pat i.pat)) :
    f.Strong := by
  refine strong _ hc hg ?_
  intro X E
  have h : Set.range (f.cut (X := X)) = m.patch L e X := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨_, (hs _).mp ⟨q,rfl⟩, (cut q).symm⟩
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨q,rfl⟩ := (hs _).mpr ht
      exact ⟨_, cut q⟩
  rw [h,f.sendForm_line lin E]
  exact m.repaid L d Label.pat Label.at_level E

theorem lit {e : T.Active x} [e.Valid] [e.R.Coherent]
    (d : e.Diagonal) [d.Good] (f : BasedMap S.F e.F) (hc : f.CutExact)
    (cut : ∀ {X} (p : (S.bundle X).Cut), f.cut p = e.cut (S.see p))
    (lin : ∀ i, f.unitForm (line i) = witnessLine d i.pat) :
    S.LitBy e f where
  cut _ p := cut p
  strong := aligned .id hs hg d f hc (fun p => by rw [Move.emb_id,cut])
    (fun i => by rw [Move.pat_id,lin])
  cutExact := hc
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
