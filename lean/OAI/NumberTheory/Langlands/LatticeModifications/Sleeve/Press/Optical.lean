module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Press.Edition

/-!
# Neutral aperture comparison input
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Mandate
open scoped _root_.Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {M : Machine I}

open Cuisine
variable {r : Cab M P}

open Peak Rees LongBridge
variable [Serre.Available.{0}]

namespace Press
variable {e : Staff M} {j : Jubilee P}
variable (T : Press r e j) (h : ℚ)
    (w : Wash r.U r.lamp r.bare.lamp)
    (R : Recipe r.U r.bare.lamp (Worth.Mask S))

/-- Comparison for one log.
Use at the neutral seat, with width `x`. -/
def Seen (x : Qty) (l : Log r e j) :=
  let c := T.booth.chest l
  (∃ (g : (plank r.U r.bare.lamp).ok (glow r.bare.lamp l.box))
    (ok : Ready r.U c.vault l.box)
    (A : IsoA c.cash (w.F (meal r.U r.bare.lamp l.box)))
    (B : IsoA ((T.B.delta h).obj l) (w.F (R.total j.Ω x l.box).obj)),
    w.Mirror g c.vault ok A.hom ∧
    ∀ t, T.B.beta h t l ≫ₐ B.hom = A.hom ≫ₐ w.F.map ((R.total j.Ω x l.box).β t))
  ∧ ∀ z ≤ j.Ω, ¬Thick z → len _ (R.total z x l.box).obj = 0

/-- Comparison through ground seats at the aperture. -/
def Optical :=
  ∀ {x}, Balanced (west r e j) (east r e j) x →
    ∀ {A m E c}, Slot (r.station P.F) A m x E c →
      let l := (ground (west r e j) (east r e j) x).bracket (.word A E)
      l.Open T.duo h → T.Seen h w R x l
