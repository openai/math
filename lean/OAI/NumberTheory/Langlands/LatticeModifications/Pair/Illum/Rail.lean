module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Moonlight
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Dawn

/-! # Subdivision of static service -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG

class RailLaw : Prop where
  bare {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
    {U : UFrame I} {p s d F m} :
    (f.years I).Age U p s d F m →
    ∀ c, Routes (f.bare U F m c) (F.light s)
  paid {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
    {U : UFrame I} {p s F m} {t : XP.Narrow (f.years I)} {a} :
    t.Backed U F a m p s →
    ∀ c, Routes (f.paid U F m c t a) (F.light s) ∧
      ∀ x v, F.supports x → F.White v → ∀ b,
        Nonempty (Duet f U F m c t a (F.light s) x b v)

class PaleLaw : Prop where
  paid {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
    {U : UFrame I} {p s F m} {t : XP.Narrow (f.years I)} {a} :
    t.Backed U F a m p s →
    ∀ c, Moonlight f U F m c t a (F.light s)

lemma coreLaw [RailLaw] [PaleLaw] [ProjectorLaw] [CastLaw] [Stock.StepLaw]
    [DayLaw] [Bare.Hand] : CoreLaw where
  day w h c := daytime h w (RailLaw.bare h c)
  night w h c :=
    let v := PaleLaw.paid h c
    let r := RailLaw.paid h c
    ⟨r.1,v.produces,fun b => v.movie b w r.1,v.wax,r.2 _ _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
