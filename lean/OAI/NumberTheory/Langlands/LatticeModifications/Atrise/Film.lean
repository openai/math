module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrise.Mint
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Look

/-!
# Passive snapshot through rank-dress
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Atrise

open Couture Stereo Supply
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X : WireSys B.N} [Reamp.{0}]
variable (h : Hallway M g) (d : RankDress X.op M)

/-- The mission at a year, clearance direction to record sigils. -/
abbrev snap (r : (B.script S X).Record) (A : Tokens) (U : B.N.op) :
    Sight h.shop X :=
  ⟨(h.look d).y,(h.look d).v,r,A,U⟩

def negative :
    X.op.Emb ((h.look d).y.wire.seq d.m.wire.contract).wireSys where
  toHom := d.m.cut.toHom
  rk_app := d.m.cut.rk_app
  app_cyl Y V p := by
    refine (d.m.cut.app_cyl Y p).trans ?_
    let r := (tRight (d.m.wire Y)).sub (d.m.cut p)
    change (d.m.wire.mul V Y).hom.push r =
      ((d.m.wire.mul V Y).hom ≫ₐ aid _).push r
    rw [Mor.seq_aid]

lemma lengths (k : (h.look d).y.Key h.shop) (r : g.Ready) :
    AllLengths d.m.cat where
  exists_len b hb := by
    let Y := g.costumer.aux b
    refine ⟨d.m.wire Y, Eq.trans ?_ (r.on.aux hb)⟩
    let := d.sound
    suffices len _ (d.m.wire Y) = len _ (d.console.w.F (d.m.wire Y)) from
      this.trans ((d.center.len_eq (d.expand Y)).trans (k.shiny.rank Y))
    rw [d.console.scales.len_mul, one_mul]

lemma speaks {r A U} (p : (snap h d r A U).cut) :
    d.console.w.F.sub (flash (snap h d r A U) (negative h d) p) =
      (snap h d r A U).speak p := by
  erw [flash, d.console.scales.exact.sub_push]
  let z := snap h d r A U
  have e : d.console.w.F.sub (negative h d (payload z p)) = z.glare (z.«seal» p) :=
    (((z.seal_glare p).trans (d.base (payload z p))).trans
      (d.console.base_sub _)).symm
  rw [e]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Atrise
