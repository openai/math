module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Level

/-!
# Kernel descent through a lens: API seam SqueezeKS

A sparse positive-authentication test: do the higher kernels come from the source?
Aperture by aperture (or mask by mask), no prior kernel at source is needed.
Only test a cofinal collection and *one* spot there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

open Projector Stereo

section
variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}

variable {b : x.U.Branch y.U} {P : Projector x y b}

/-- One positive-charge Swell, one strip, one source subobject witnessing descent. -/
def KSPoint (h : P.Plugged) (r : Recipe y.U y.v.lamp Z) (z : Z) (q : Qty) :=
  ∃ a w d c, 0 < c ∧ Swell x.M x.hedge.st q a w d c ∧
    ∃ (b : Batch y.M.N) (u : P.Band) (s : Strip u a b) (hv : Holds x a)
      (S : Sb (meal x.U x.v.lamp a)),
      Paints h.flash.left (Flash.right _ y.H) ((s.place h).total hv) S (r.k q b z)

/-- At every Swell a source witness through all strips. -/
def KSAll (h : P.Plugged) (r : Recipe y.U y.v.lamp Z) (z : Z) (q : Qty) :=
  ∀ {a w d c}, Swell x.M x.hedge.st q a w d c →
    ∃ S, ∀ (b : Batch y.M.N) (u : P.Band) (s : Strip u a b) (hv : Holds x a),
      Paints h.flash.left (Flash.right _ y.H) ((s.place h).total hv) S (r.k q b z)

end

class SqueezeKS [Serre.Available.{0}] : Prop where
  test {K : Ac.{0}} [Tensor K]
      {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
      {p : x.Buttons} {s : ℕ → ℕ} {t : Twin} {m : S.Records}
      {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
      {b : U.Branch V} {k : Calendar x b y} {q : y.Buttons} {n : T.Records}
      {Z : Type} [GeneralizedBooleanAlgebra Z]
      {σ : Strait t} {r : Recipe V (y.lamp n) Z}
      {z : Z} {h : (k.harbor t.face m n).Plugged}
      {high : Qty → Prop} {a w : Qty} :
    Ready U p s t m → Ready V q s t n → k.Match m n → Mirrors k p q →
    σ.Sound → Level σ n r → Async (n.station V t.face) t r high →
    σ.Wide a → t.face.Sunray w → high (a+w) →
    KSPoint h r z (a+w) →
    KSAll h r z a

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
