module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sight.Light
public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit
import OAI.NumberTheory.Langlands.LatticeModifications.VendorCurrency

/-!
Printing an equal stamp through record enlargement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Supply
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
  {W : WireSys B.N} (z : Sight s W)

/-- Shot with varying sigil and bill. -/
private def printWord (w : Sigils) (H : z.x.a.B.N)
    (d : Mor (z.shot.wire (g.lib.v w)) H) (x : B.Cuts S W w) :
    Sb (z.shot.eval (bipro (fun _ : Unit => z.shot.aux ⊗ₒ H))) :=
  (z.shot.eval.map ((z.shot.wire.mul (g.lib.v w) z.X).inv ≫ₐ
      (d ▷ₐ z.shot.aux) ≫ₐ
      (tBraid ..).hom ≫ₐ
      bipro.incl (fun _ : Unit => z.shot.aux ⊗ₒ H) ())).push
    (z.shot.port.cyl z.X (z.shot.port.cyl (g.ribbon.v w)
      ((z.x.special z.v).sp (W.toOp _ x))))

private lemma print_eq {w w' : Sigils} {H H' : z.x.a.B.N}
    {d : Mor (z.shot.wire (g.lib.v w)) H}
    {d' : Mor (z.shot.wire (g.lib.v w')) H'}
    (e : w = w') (b : ArrowEq d d')
    {x : B.Cuts S W w} {y : B.Cuts S W w'} (a : x ≍ y) :
    printWord z w H d x ≍ printWord z w' H' d' y := by
  subst w'
  subst_vars
  have h := b.tgt
  subst H'
  rw [b.eq]



namespace Sight

variable {r : (B.script S W).Record}

lemma loud_word (n : r.Sound) (e : r.Enlarges z.r) (a : z.A ⊆ z.r.tray.kit.tokens) :
    z.w = ({z with r} : Sight s W).w := by
  change _ = (r.tray.base z.A).withZoom _
  rw [← Tray.base_eq n.names e.sub a]
  refine Badges.withZoom_congr fun _ hb => ?_
  obtain ⟨p,hp,b⟩ := Finset.mem_biUnion.mp ((n.names.mono e.sub).base_sub a hb)
  simp only [Tray.badgeZoom, Tray.zoom, (Ticket.badge_spec b).1,
    n.names.lookup (e.sub hp), (n.names.mono e.sub).lookup hp]

lemma louder [Dust.ChartKit] (k : z.x.Key s)
    (o : z.r.Sound) (n : r.Sound) (e : r.Enlarges z.r)
    (a : z.A ⊆ z.r.tray.kit.tokens) (p : z.A.Plain)
    {x : z.cut} {y : ({z with r} : Sight s W).cut} (h : x ≍ y) :
    z.speak x ≍ ({z with r} : Sight s W).speak y :=
  print_eq z (z.loud_word n e a) (k.shiny.bill_agrees o n e a p) h

end Sight

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
