module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Skate.Reach
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Tiling

/-! # The two remaining slide seams -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


class Skating : Prop where
  skate [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T}
    {U : UFrame I} {F G : Face} {m n : T.Records} {b : x.Buttons} {s : ℕ → ℕ}
    {t : Narrow x} {a : ℚ}
    {D} (age : x.Age U b s D F m)
    (hb : t.Backed U G a n b s)
    {r} (aug : Theme.Records.Augment U F m G n r)
    (j : (x.stage U).Includes F m G n) :
    ∃ (σ : Type) (_ : Fintype σ) (d : σ → ℕ),
      Nonempty (Skate (j.seeds F.plainHead.eff) t a d)

class Recoil : Prop where
  reissues [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T}
    {U : UFrame I} {F G : Face} {m n : T.Records} {b : x.Buttons} {s : ℕ → ℕ}
    {t : Narrow x} {a : ℚ}
    {D} (age : x.Age U b s D F m)
    (hb : t.Backed U G a n b s)
    {r} (aug : Theme.Records.Augment U F m G n r)
    (j : (x.stage U).Includes F m G n)
    {σ : Type} [Fintype σ] {d : σ → ℕ}
    (k : Skate (j.seeds F.plainHead.eff) t a d)
    (w : (x.scene U F m).seed.Obj)
    {P : Paint x m} {y : ℚ}
    (eq : ∀ᶠ i in U.f, ∀ A ⊆ (m.kit i).tokens, A.Fits F → A.Plain →
      HEq (P.cut i A) (((t.duo G a n).hi y).cut i A)) :
    k.Reissues w y P

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
