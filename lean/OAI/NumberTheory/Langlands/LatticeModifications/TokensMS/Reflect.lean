module

public import OAI.NumberTheory.Langlands.LatticeModifications.TokensMS.Hallway

/-!
# Strict columns also in the rank-dress model

Annual reading.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TokensMS

open Supply Dust Couture
open scoped Ac

section

variable {Ω : Store.{0}} {book : ChartBook Ω} {K : Ac.{0}} [Tensor K] {W : WireSys K}
  {M : PackOn book K} (d : RankDress W M)

theorem lower {C R : d.armor.B.N} (p : Mor C C) (t : Mor C R)
    (h : ∀ {X} (f : Mor X ((d.armor.eye ()).eval C)),
      f ≫ₐ (d.armor.eye ()).eval.map t = 0 → f ≫ₐ (d.armor.eye ()).eval.map p = f)
    {X : d.m.cat} (f : Mor X (d.m.wire.contract C)) (z : f ≫ₐ d.m.wire.contract.map t = 0) :
    f ≫ₐ d.m.wire.contract.map p = f := by
  apply d.console.faithful
  rw [d.console.w.F.map_seq]
  exact h (d.console.w.F.map f) (by
    change _ ≫ₐ d.console.w.F.map (d.m.wire.contract.map t) = 0
    rw [← d.console.w.F.map_seq, z, d.console.w.F.map_zero])

end

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {W : WireSys B.N}
  {h : Hallway M g} {m : (B.script S W).Record} [Reamp.{0}]

theorem below {d : RankDress W.op M} (r : g.Ready) (k : h.Keyed (h.look d)) (a : m.Sound)
    (c : Cell Badge) (s : c.Fits m.tray.badges) :
    let F := d.m.wire.contract
    let w := (h.actor (h.look d)).weave m
    ∀ {X : d.m.cat} (f : Mor X (F (w.cell c).col)), f ≫ₐ F.map (w.cell c).d = 0 →
      f ≫ₐ F.map (w.retract c ≫ₐ w.inc c) = f := by
  intro F w X f z
  exact lower d _ _ ((top r k a).solution c s) f z

end OAI.NumberTheory.Langlands.LatticeModifications.TokensMS
