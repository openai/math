module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagRetAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalFamily
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.Normalize
import OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.Draft
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WatchLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RetractNeutral

/-!
# Simulation by arithmetic elimination

Take a normalized family and the ultralimit of its labs. Here it is
convenient that we can use *any* size-small ultralimit as a hub for
arithmetic elimination, then apply EC to the resulting extension.

Draft simulation → polar semiflatness → elimination → EC germ return.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Simulation

open ArithmeticIntersections Arith Elim Filter
open scoped Ac

variable {O : Arith} [Full O] [Trimmed O]
variable {I : O.N → Type} {X Y : O.N}

namespace Lab

variable (L : Lab I)

private abbrev src := Hub.home O
private abbrev aux := O.nGen L.H

private abbrev cell (x : I X) : src.Cut L.aux (O.nIncl X) :=
  O.nGen.sub (L.cut x)

private theorem cell_map (x : I X) (g : Mor X Y) :
    (src.plates L.aux).map (O.nIncl.map g) (L.cell x) =
      O.nGen.sub ((L.H ◁ₐ g).push (L.cut x)) := by
  rw [Hub.home_plates_map, O.exact_nGen.sub_push, NWire.tMap, AF.map_aid]
  rfl

private theorem cell_cyl (x : I X) (Y : O.N) :
    (src.ten L.aux).cyl (O.nIncl Y) (L.cell x) = O.nGen.sub (L.left x Y) := by
  rw [Hub.home_cyl, left, O.exact_nGen.sub_push, NWire.cyl, NWire.assoc]
  rfl

private theorem cell_lcyl (X : O.N) (y : I Y) :
    (src.ten L.aux).lcyl (O.nIncl X) (L.cell y) = O.nGen.sub (L.right X y) := by
  rw [TensorPP.lcyl, cell_cyl, Hub.home_plates_map, right, O.exact_nGen.sub_push, NWire.tMap,
    AF.map_aid]
  rfl

end Lab

private theorem makeDraft {A : Type} {U : UFrame A} {lab : A → Lab I} {s : Size I}
    (f : Family U.f lab s) (one : ∀ i, len O.N (lab i).H = 1)
    {k : Hub O} {K : k.R.Spectator}
    (P : PlateLimit U (fun _ => Hub.home O) (fun i => (lab i).aux) k K.obj.gen)
    (mk : ∀ {X} (x : I X), ∃ q, P.rel (fun i => (lab i).cell x) q ∧
      (k.obj K.obj (O.nIncl X)).Clear q) :
    ∃ t, Draft U.f lab s k.m K t := by
  choose p hp hc using @mk
  refine ⟨fun x => p x.name, hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X x
    refine tendsto_nhds_unique (P.rank (hp x)) ((f.rank x).congr fun i => ?_)
    rw [one, div_one]
    exact (NWire.rank _).symm
  · intro X x z hz
    refine P.eq' (P.old (O.nIncl X) (O.nGen.sub z)) (hp x) (hz.mono fun i hi => ?_)
    rw [Hub.home_old, Lab.cell, hi, NWire.lcyl]
  · intro X Y x y g hg
    refine P.mono' (P.map (O.nIncl.map g) (hp x)) (hp y) (hg.mono fun i hi => ?_)
    rw [Lab.cell_map]
    exact (NWire.le _ _).mpr hi
  · intro X Y x z hz
    refine P.eq' (P.cyl (O.nIncl Y) (hp x)) (hp z) (hz.mono fun i hi => ?_)
    rw [Lab.cell_cyl, hi]
  · intro X Y y z hz
    refine P.eq' (P.lcyl (O.nIncl X) (hp y)) (hp z) (hz.mono fun i hi => ?_)
    rw [Lab.cell_lcyl, hi]
  · intro X Y x y z hz
    refine P.mono' (hp z) (P.inf (P.cyl (O.nIncl Y) (hp x)) (P.lcyl (O.nIncl X) (hp y)))
      (hz.mono fun i hi => ?_)
    rw [Lab.cell_cyl, Lab.cell_lcyl, ← O.exact_nGen.sub_inf]
    exact (NWire.le _ _).mpr hi
  · intro X Y x y z hz
    refine P.eq' (hp z) (P.sup (P.cyl (O.nIncl Y) (hp x)) (P.lcyl (O.nIncl X) (hp y)))
      (hz.mono fun i hi => ?_)
    rw [Lab.cell_cyl, Lab.cell_lcyl, ← O.exact_nGen.sub_sup, ← hi]

variable [LimitsAPI] [DiagonalFamilyAPI] [SeedAPI] [ECRetAPI]

set_option backward.isDefEq.respectTransparency.types false in
private theorem solveNormalized {A : Type} {U : UFrame A} [U.CI]
    {lab : A → Lab I} {s : Size I}
    {Λ} (ec : O.EC Λ) (r : Resources O)
    (f : Family U.f lab s) (one : ∀ i, len O.N (lab i).H = 1) :
    ∃ g, g.NeBot ∧ CountableInterFilter g ∧ Simulates U.f lab s g := by
  have stable : Zone.Stable (fun _ : Hub O => True) := by intro _ _ _ _ _ _ _; trivial
  obtain ⟨k, -, ⟨l⟩⟩ := stable.limit U (h := fun _ => Hub.home O) (fun _ => trivial)
  let H (i) : O.Spectator := ⟨O.ofN (lab i).H, one i, O.neutral_ofN _⟩
  obtain ⟨K,⟨b⟩⟩ := l.spectator H
  obtain ⟨t,d⟩ := makeDraft f one (l.plateLimit b) (fun {X} x => by
    simp only [l.rel_plateLimit]
    refine (l.plate b (O.nIncl X)).exists_clear (x := fun i => (lab i).cell x) ?_ ?_
    · refine .of_forall fun i => Bundle.Neutral.tensor (H i).neutral ?_
      rw [show (Hub.home O).m = Map.id O from rfl, Map.id_bundle]
      exact O.neutral_ofN X
    · exact .of_forall fun i => (Hub.home_clear ..).mpr (O.clear_sub_nGen ((lab i).cut x)))
  obtain ⟨S,_,_,n,hn,⟨φ⟩⟩ := d.film r k.strong f
  exact φ.simulates ((ECRetAPI.ret ec n hn).neutral hn)

public theorem API.resolve : API where
  simulate {R} _ {_} ec r := by
    have := ec.trimmed
    intro I A l _ lab s f
    obtain ⟨B,U,L,_,f',one,h⟩ := f.normalize (fun x hx => by
      obtain ⟨P,n,r⟩ := r.ranks _ hx
      exact ⟨n.inN,r⟩)
    obtain ⟨g,hg,hc,sim⟩ := solveNormalized ec r f' one
    exact ⟨g,hg,hc,h g sim⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Simulation
