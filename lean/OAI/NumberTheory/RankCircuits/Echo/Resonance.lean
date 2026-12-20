/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Luminescence
public import OAI.NumberTheory.RankCircuits.Echo.Proportion
public import OAI.NumberTheory.RankCircuits.Echo.Saturate
public import OAI.NumberTheory.RankCircuits.SQ.Eng.Board

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
set_option synthInstance.maxSize 4096


variable {z : Station} {k : Setup z}

open Prism Eng Filter

/-- A coherent center Y, given by slots. No legality needed. -/
structure Backdrop (k : Setup z) (m : Scale) (Y : k.space.Flag)
    (y : ∀ s, (z.X s).Flag) : Prop where
  box : Y.box m.v
  boxes (s) : (y s).box m.v
  portrait {s} : s.Good k.f → k.Portrait s Y (y s)
  restriction {s u} : s.Good k.f → u.Good k.f → u ≤ s → z.arcFlags s u (y s) = y u
  compat {r s t} : Solid r z m → s.Good k.f → t.Good k.f →
    r.Fits z s → r.Fits z t → ∀ a, (r.φ z s (y s)).cut a ≡ₐ[m] (r.φ z t (y t)).cut a

/-- Repositioning the prox center X at small widths. -/
def LitFrom (k : Setup z) (m : Scale) (ε lam : ℝˢ) (X Y : k.space.Flag) : Prop :=
  0 ≤ lam ∧ lam ≼ 1 ∧
  ∀ w, 0 < w → w ≤ ε → m.Mod w⁻¹ →
  ∃ A, k.Pilot w X A ∧
  ∀ F : (z.V w).Flag, F.box (20 * m.v) →
    prox k lam X Y ≤ₐ[m.v]
      (-(z.sec w).dg F / z.G.res w).val + lam * (F.nd A).val ^ 2 / 2 + ε ^ 3


variable {I : Type}

/-- Side viewed from one board slot. -/
abbrev side (Q : Board z I) (y : ∀ s, (z.X s).Flag) (L : Q.Flags) (i : I) : Side z :=
  ⟨Q.s i, Q.d i, y (Q.s i), L i⟩

/-- Layout, ideal displacements, and demonstrations. -/
structure Flash (k : Setup z) (m : Scale) (p : HPrime) (ε ξ η : ℝˢ)
    (Q : Board z (I × Bool)) (y : ∀ s, (z.X s).Flag) (L : Q.Flags) : Prop where
  range : m < k.g
  photo : Photo z m p ε ξ
  blur : 0 ≤ η ∧ η ≼ 1
  fair : Q.Fair ε
  bonds (i) : Bond p (Q.s (i,true)) (Q.s (i,false))
  matched (i) : Q.p (i,true) = Q.p (i,false)
  span : ∃ a, 0 < a ∧ ∀ i, a ≤ (Q.s (i,true)).a ∧ (Q.s (i,true)).b ≤ a*p.num
  stable (i a) : z.Stable (Q.s i) k.f ((L i).cut a)
  nudge (i) : (L i).Nudged (y (Q.s i)) (Q.d i)
  demo (i) : Demonstrated p m (side Q y L (i,true)) (side Q y L (i,false)) ε ξ η


/-- Echo seam. -/
class Resonance : Prop where
  echo {z : Station} {k : Setup z} {I : Type} [Fintype I]
    {m : Scale} {p : HPrime} {ε ξ η lam : ℝˢ}
    {Q : Board z (I × Bool)} {y : ∀ s, (z.X s).Flag} {L : Q.Flags}
    {X Y : k.space.Flag}
    (fl : k.Flash m p ε ξ η Q y L) (center : k.Backdrop m Y y)
    (prox : k.LitFrom m ε lam X Y) :
    Q.Ideal ε (fun i => y (Q.s i)) L ∧
    ∀ᶠ b in Swell, Q.Echo k m ε lam b (4*η) X Y (fun i => y (Q.s i)) L

end OAI.NumberTheory.RankCircuits.SQ.Setup
