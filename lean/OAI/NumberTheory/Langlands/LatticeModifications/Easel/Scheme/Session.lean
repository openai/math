module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Coat
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Stretch
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Contract
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Reprint

/-!
# One-tray vacuum certificates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open Vacuum Dust Finset




def g (j : Job) : ℝ := j.e / 8
lemma g_pos (j : Job) : 0 < g j := div_pos j.epos (by norm_num)

variable {N : Ac.{0}} [Tensor N]

structure Spin (P : Shelf) (c : Cost N) (b : Book N Badge) (r : RateCard) (j : Job) : Prop where
  free {X Y} : P.Multi X → P.Multi Y → Disjoint X Y → P.Lags Y X →
    UpTo j.L (X ∪ Y) → Balanced Y →
    Insert.Single c (b.mul X Y (X ∪ Y)) none (j.e * r.unit X)

structure Setup (S : Scheme) (d : Draft) (T : Tray) (r : RateCard)
    (c : Cost N) (w : Weave N Badge) (j : Job) : Prop where
  legible : S.Legible d T
  installation : Installation T.badges c w
  sorted : r.Sorted T
  drift : T.kit.tokens.card * (dials d).drift ≤ 1
  swivel : Swivel (T.shelf S.face) r c w.b j
  spin : Spin (T.shelf S.face) c w.b r j
  ratio {A m} : TestWord S.face T.kit j.R A m →
    ∀ b : Bank, b.Fits T.kit A m → b.ratio (S.scale d r) m ≤ 5*j.e

structure Measure (S : Scheme) (d : Draft) (T : Tray) (r : RateCard)
    (c : Cost N) (w : Weave N Badge) (vol : (Col → ℝ) → ℝ) (j : Job) (A : Tokens) : Prop where
  rank : Box S.face T.kit j.R' A → A.Nonempty → S.Coat A →
    let x := c.rank ((S.book d w).v A) / r.unit (S.base d A)
    let v := vol A.widthR
    x ≤ v + g j ∧ (A.Plain → v - g j ≤ x)

structure Pair (S : Scheme) (d : Draft) (T : Tray) (r : RateCard)
    (c : Cost N) (w : Weave N Badge) (j : Job) (A B : Tokens) : Prop where
  gate : A.Nonempty → B.Nonempty → S.Coat B → Blank B → Disjoint A B →
    (T.shelf S.face).Lags (S.base d B) (S.base d A) →
    ∀ v : Spigot (w.v (S.cell d B)), v.Rotor c.rank →
      c.loss (w.gate (S.base d A) (S.cell d B) v) ≤ g j * r.unit (S.base d A)

structure Session (S : Scheme) (d : Draft) (T : Tray) (r : RateCard)
    (c : Cost N) (w : Weave N Badge) (vol : (Col → ℝ) → ℝ) (j : Job) : Prop
    extends Setup S d T r c w j where
  measure {A} : A ⊆ T.kit.tokens → S.Measure d T r c w vol j A
  pair {A B} : A ⊆ T.kit.tokens → B ⊆ T.kit.tokens → S.Pair d T r c w j A B

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
