module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Rich
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.LabBench
public import OAI.NumberTheory.Langlands.DG.StableDiag
public import OAI.NumberTheory.Langlands.Probe.Model

/-!
# Pricing tester representations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test
open DG Lab
open _root_.CategoryTheory


variable {ι σ : Type} (S : Test ι) (C : DGCat.{0})

/-- Tester representations in C. -/
abbrev Rep := S.T ⇉ C

/-- Evaluation on a packet. -/
abbrev atPacket (a : S.Packet) : Strict (S.Rep C) C := vert C (S.gen.obj a)

variable [Stable C]

abbrev Pencil.evals {S : Test ι} [Finite σ] {g} {s : Stencil σ ι} (α : S.Pencil g s)
    (x : σ → ℚ) : (S.Rep C).triCat ⥤ C.triCat :=
  (S.atPacket C (α.f.obj (Probe.bundle g x))).h

variable {C} (P : Price C.triCat)

/-- Interpolation axiom for the tester Euler polynomial. -/
def Represents (X : (S.Rep C).Obj) (p : MvPolynomial ι ℂ) : Prop :=
  ∀ a, P.Z ((S.atPacket C a).obj X) =
    S.rank a * MvPolynomial.eval (rc (qr (S.label a))) p

/-- Euler polynomial on tester representations. -/
def euler (X : (S.Rep C).Obj) : MvPolynomial ι ℂ :=
  Classical.epsilon (S.Represents P X)

variable (C)

/-- A technical condition for naming the tester venue. -/
def Feasible : Prop := Nonempty (Price (S.Rep C).triCat)

variable {C}


/-- Price matches any full stencil model covering the position in question,
with the stencil taken in strictly positive directions. -/
def QuotedAt (z : ι → ℂ) (Q : Price (S.Rep C).triCat) : Prop :=
  ∀ {σ : Type} [Fintype σ] {s : Stencil σ ι}, s.Full → (∀ j, S.cone.Pos (qr (s.dir j))) →
    ∀ {g} (α : S.Pencil g s) {V}, Probe.Model g (α.evals C) P V →
    ∀ u ∈ Probe.upper, s.route u = z → Q = V u

/-- A choice of venue on the tester's representations. -/
@[instance_reducible] def venue (h : S.Feasible C) : Venue S.cone where
  C := S.Rep C
  P := {
    price z := letI : Nonempty _ := h
              Classical.epsilon (S.QuotedAt P z)
    χ := S.euler P
  }

structure Priced (d : ℕ) : Prop where
  feasible : S.Feasible C
  bench : (S.venue P feasible).P.Bench d
  complete {z} : z ∈ S.cone.tube → ((S.venue P feasible).P.price z).Complete
  represents (X) : S.Represents P X (S.euler P X)
  quoted {z} : z ∈ S.cone.tube → S.QuotedAt P z ((S.venue P feasible).P.price z)

class TariffLaw : Prop where
  priced {ι : Type} {S : Test ι} {d} {C : DGCat.{0}} [Stable C] {P : Price C.triCat} :
    S.Rich d → P.Complete → S.Priced P d

theorem Rich.priced [TariffLaw] {S : Test ι} {d : ℕ} {P : Price C.triCat}
    (r : S.Rich d) (p : P.Complete) : S.Priced P d := TariffLaw.priced r p

end OAI.NumberTheory.Langlands.LatticeModifications.Test
