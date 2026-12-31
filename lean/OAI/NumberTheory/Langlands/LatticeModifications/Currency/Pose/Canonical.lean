module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Pose
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Refit
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Tax.Identity

/-!
# Pose an ordinary booth
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac
set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

universe u u'

variable {S E R : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
    [Tensor R] [Abel R] [Measured R]
    {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}


namespace Pose
variable {v : Venue.{u} d r} {w : Venue.{u'} d r}
    (g : Booth v.hall) (h : Booth w.hall) {bank : Bank S} {M : Type}

/-- Canonical pose of a booth. -/
abbrev canonical : Pose (.id S) v where
  shape := g.shape
  slot i := ⟨g.idx i, v.hall.wire (g.idx i), .refl _⟩
  price := g.price
  edge := g.edge
  move := g.move

lemma canonical_compare : (canonical g).compare = g.station.compare := by
  funext i
  apply AI.ext
  intro a
  change F.map (aid _) ≫ₐ A.wr (aid _) a ≫ₐ ((g.station.compare i).app a).hom = _
  erw [AF.map_aid, Mor.aid_seq, A.wr_aid, Mor.aid_seq]

lemma canonical_good (hg : g.Good) : (canonical g).Good where
  projects := hg.projects
  edge a p k := by
    erw [canonical_compare]
    exact hg.edge a p k

lemma canonical_paired (c : Deal v.hall w.hall M) :
    (canonical g).Paired (canonical h) (imprint g h c) c where
  test i j ω := by
    rw [Tax.id_liftCut]
    exact Swivel.refl d _
  mass _ _ := rfl

lemma canonical_quotes {χ : v.cat → ℝ} {K} :
    Quotes bank (canonical g).station χ K ↔ Quotes bank g.station χ K :=
  Refit.quotes_iff g.station (canonical g).cap (canonical_compare g)

lemma canonical_quoted {χ : v.cat → ℝ} :
    (canonical g).Quoted bank χ ↔ Currency.Quoted g.station bank χ :=
  exists_congr fun _ => canonical_quotes g

lemma canonical_cquoted {χ : v.cat → ℂ} :
    (canonical g).CQuoted bank χ ↔ Currency.CQuoted g.station bank χ :=
  and_congr (canonical_quoted g) (canonical_quoted g)

variable [GeneralizedBooleanAlgebra M] {Ω : M} (k : Imprint g.station.wire h.station.wire M)

lemma canonical_read {χ : v.cat → ℝ} {ψ : w.cat → ℝ} {z : ℝ} :
    Reading (canonical g).station (canonical h).station k bank Ω χ ψ z ↔
    Reading g.station h.station k bank Ω χ ψ z :=
  Refit.read_iff g.station h.station k (canonical g).cap (canonical h).cap
    (canonical_compare g) (canonical_compare h)

lemma canonical_color {χ : v.cat → ℂ} {ψ : w.cat → ℂ} {z : ℂ} :
    ColorReading (canonical g).station (canonical h).station k bank Ω χ ψ z ↔
    ColorReading g.station h.station k bank Ω χ ψ z :=
  Refit.color_iff g.station h.station k (canonical g).cap (canonical h).cap
    (canonical_compare g) (canonical_compare h)

end Pose
end OAI.NumberTheory.Langlands.LatticeModifications.Currency
