module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Breeze
import OAI.NumberTheory.Langlands.FundamentalCurve.Pool

/-! Gale from placement on unary wires. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open FundamentalCurve Shadow Forms TimeGroup _root_.CategoryTheory
open scoped Ac RealInnerProductSpace
attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k]

private theorem tr {G : Ground} {A : Arena G} (W : Wires A k) [W.Laws]
    (z : G.Z) {R : CommAlgCat.{0} k} {X} {ρ : R →ₐ[k] W.End X}
    (hr : (W.meter X).Rational ρ) :
    ∃ σ : R →ₐ[k] W.End X, (W.meter X).Rational σ ∧
      ∀ x, W.tr z (KEnd.hom (ρ x)) = KEnd.hom (σ x) :=
  ⟨{
    toFun x := W.tr z (KEnd.hom (ρ x))
    map_zero' := by rw [map_zero]; exact W.score.tr_clear z W.score.clear_zero
    map_one' := by rw [map_one]; exact W.score.tr_clear z (W.clear_aid X)
    map_mul' x y := by rw [map_mul]; exact W.seq.tr z (hr y) (hr x)
    map_add' x y := by rw [map_add]; exact W.score.tr_add z (hr x) (hr y)
    commutes' c := by rw [ρ.commutes]; exact W.score.tr_clear z (W.clear_scalar c X)
  }, fun x => W.score.rat_tr z (hr x), fun _ => rfl⟩

variable [Points k] {B : Base} [B.R.NeutralTensor] {T : Tower B} {D : Dock T k}
  [D.U.W.Laws]

public theorem gale (u : Aim D) (f : D.U.G.Z → T.Z)
    (sc : ∀ z, scale (f z) = scale z)
    (d : D.Valid) (s : D.U.F.WireStable D.U.K.meter)
    (on : ∀ z {X} (x : B.R.view.A X X), D.U.W.rat x →
      T.D.eval (f z) (B.R.view.graph x) = B.R.view.graph (D.U.W.tr z x))
    (pull : ∀ z {R : CommAlgCat.{0} k} {ρ σ : R →ₐ[k] D.U.m.R},
      D.U.K.meter.Rational ρ → (∀ x, σ x = D.U.s.tr z (ρ x)) →
        ∀ y, u (D.U.K.meter.v D.U.m σ y) = D.U.H.pull z (u (D.U.K.meter.v D.U.m ρ y))) :
    Gale u f where
  scale := sc
  steer z {R X ρ} h hr := by
    obtain ⟨σ, hs, k⟩ := tr _ z hr
    refine ⟨σ, hs, fun x => (on z _ (hr x)).trans (congrArg _ (k x)), fun y => ?_⟩
    obtain ⟨i, hi⟩ := D.U.pool.wire_onto ⟨X, h⟩
    let w := D.U.pool.single _ _ hi
    let j := d.studio.good
    erw [← s.place j.toSound w hr, ← s.place j.toSound w hs]
    refine pull _ ?_ ?_ _
    · exact fun x => (j.pres w).rat_iff.mpr (hr x)
    · exact fun x => (((j.pres w).tr z (hr x)).trans (congrArg (D.U.F.put w) (k x))).symm

end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
