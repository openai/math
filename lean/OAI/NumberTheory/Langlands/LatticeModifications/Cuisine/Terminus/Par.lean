module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Bank

/-!
# Price schedule comparison

Suppose we have two banks and wages related as in `awarded_iff`.
`pays_iff`: suppose also prices and volumes have scaled by the same
factor from the first to the second (through eligible poses).
Then payment at those prices is invariant.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}


open Stereo

structure Par (α : ℝ) (q : Qty) (b : ℚ) (r s : Wage.Rates Z) : Prop where
  bare (z : Z) : s.recipe q z = α * r.recipe q z
  cut : s.cut q b = α * r.cut q b
  earn (z : Z) : s.earn q b z = α * r.earn q b z

omit [Serre.Available] in
lemma par_adjust (v : Qty → ℝ) (q b) (r : Wage.Rates Z) :
    Par (v q) q b r (adjust v r) :=
  ⟨fun _ => rfl,rfl,fun _ => rfl⟩

variable {q : Qty} {b : ℚ} {r s : Wage.Rates Z}

omit [Serre.Available] in
lemma par_self : Par 1 q b r r :=
  ⟨fun _ => (one_mul _).symm,(one_mul _).symm,fun _ => (one_mul _).symm⟩

theorem Par.transfer {α} {ρ} {X : Geo x} {Y : Geo y}
    (h : Par α q b r s) (vol : Y.vol q = α * X.vol q)
    (cur : Currencies X ρ r q b) : Currencies Y ρ s q b :=
  ⟨fun _ => by rw [vol, mul_assoc, cur.bare, h.bare],
   by rw [vol, mul_assoc, cur.cut, h.cut],
   fun _ => by rw [vol, mul_assoc, cur.earn, h.earn]⟩


variable [GeneralizedBooleanAlgebra Z] {t : Twin} {wide : Qty → Prop}
variable {w : Wage x.U x.v.lamp Z} {w' : Wage y.U y.v.lamp Z}
variable (X : Bank x t w.recipe wide) (Y : Bank y t w'.recipe wide)
variable (c : Circulates x t wide w) (c' : Circulates y t wide w')
variable {B : Bight x y} (G : Bridge B) (pass : B.Pass wide w.recipe w'.recipe)
include c c' G pass

theorem pays_iff (h : Tied B w w')
    (par : ∀ q b, w.pose q b → ∃ α, Y.vol q = α * X.vol q ∧ Par α q b r s) :
    w.Pays x.hedge.st r ↔ w'.Pays y.hedge.st s := by
  rw [← awarded_normalized X c, awarded_iff X Y c c' G pass h, awarded_iff_pays Y c']
  intro q b p'
  have p := (h.pose ..).mpr p'
  obtain ⟨α,v,e⟩ := par q b p
  exact e.transfer v (currencies_normalized (X.white (c.wide p)))

theorem pays_adjust_iff (h : Tied B w w') {α : Qty → ℝ}
    (vol : ∀ q, wide q → Y.vol q = α q * X.vol q) :
    w.Pays x.hedge.st r ↔ w'.Pays y.hedge.st (adjust α r) :=
  pays_iff X Y c c' G pass h fun _ _ p => ⟨_,vol _ (c.wide p),par_adjust ..⟩

theorem pays_same_iff (h : Tied B w w')
    (vol : ∀ q, wide q → Y.vol q = X.vol q) :
    w.Pays x.hedge.st r ↔ w'.Pays y.hedge.st r :=
  pays_iff X Y c c' G pass h fun q _ p => ⟨1, by rw [one_mul, vol q (c.wide p)], par_self⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
