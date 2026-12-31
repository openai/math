module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shop
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Field
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Truncate
import OAI.NumberTheory.Langlands.LatticeModifications.Vdet
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Desk songs are viable
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open _root_.CategoryTheory AG Space Hasse

variable {R : Roster} {S : Shape R} {i : R.I} {a : Option (S.profile i).Aux}
  {b n D : ℕ} {d : (S.profile i).Desk a}
  {r : ((S.profile i).spec a).shelf (Fin n)} {ℓ : ℕ∞}
  {Y : Space R.k} {G : GD Y} {g : Y ⟶ S.atlas ℓ} {F : G.Map (S.gd ℓ) g}

private lemma points (P : Y.Pt → Prop)
    (h : ∀ (K : Type) [Field K] [Algebra R.k K] [PerfectRing K R.p]
      (x : Y (CommAlgCat.of R.k K)), P (point x ⊥))
    (y : Y.Pt) : P y := by
  induction y using Pt.inductionField with
  | point K x =>
    have := ZeroCast.algebra R.k (AlgebraicClosure K) R.p
    have := ZeroCast.charP (R := AlgebraicClosure K) R.p
    let B := CommAlgCat.of R.k (AlgebraicClosure K)
    let φ : CommAlgCat.of R.k K ⟶ B := CommAlgCat.ofHom (IsScalarTower.toAlgHom R.k K _)
    rw [← show point (Y.map φ x : Y B) ⊥ = point x ⊥ by
      rw [point_map]
      exact congrArg _ (Subsingleton.elim ..)]
    exact h (AlgebraicClosure K) _

lemma DeskTag.viable {v : Vein (S.gd ℓ) (Sig b n)} (h : S.DeskTag i D d r v) :
    ∀ y, (v.sig y).High ∧ (v.sig y).index = 0 ∧
      ((v.sig y).score [] (Sig.mid b) = 0 → (v.sig y).Terminal) := by
  apply points
  intro K _ _ _ x
  have := ZeroCast.algebra R.k K R.p
  let z := (S.pad (zero_lt_one.trans_le h.level) ⊤).app x
  have hb := Field.toIsField (CommAlgCat.of R.k K)
  rw [← show (S.forget (m := ℓ) le_top).app z = x from forget_pad ..]
  have hz := h.hasSig hb z
  have hi := S.index_wallet hb hz
  exact ⟨hz.high,hi,fun e => hz.terminal (hz.terminal_test hi e)⟩

lemma Shop.Receipt.viable {m : ℕ} {s : Shop F i d m}
    {v : Vein G (Sig b n)} (h : s.Receipt D r v) :
    ∀ y, (v.sig y).High ∧ (v.sig y).index = 0 ∧
      ((v.sig y).score [] (Sig.mid b) = 0 → (v.sig y).Terminal) := by
  apply points
  intro K _ _ _ x
  have := ZeroCast.algebra R.k K R.p
  let z := (S.pad (zero_lt_one.trans_le h.level) ⊤).app (g.app x)
  have hb := Field.toIsField (CommAlgCat.of R.k K)
  have hz := h.hasSig hb x z (forget_pad ..).symm
  have hi := (S.profile i).index_transcript hz
  exact ⟨hz.high,hi,fun e => hz.terminal (hz.terminal_test hi e)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
