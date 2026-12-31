module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Auction
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Anchor

/-!
# Pinning a static photograph
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


set_option autoImplicit false

variable [Serre.Available.{0}] [Db.Law] {F : Face}
  {O : Objective (f.years I) U F m} {g : Focus O} {e : Spool f U}

omit [Serre.Available] [Db.Law] in
private lemma wax {H : Heart} {Y : Mint H} (y : Y.Tails)
    {X} {K Z} (ξ : ∃ V, Nonempty (IsoA X (Y.rise V)))
    (r : IsoA K (Y.H0 X)) (f : Mor X (Y.rise Z)) :
    ∃ b : IsoA (Y.rise K) X, b.hom ≫ₐ f =
      Y.rise.map (r.hom ≫ₐ Y.H0.map f ≫ₐ (y.settle.app _).hom) := by
  obtain ⟨V, ⟨a⟩⟩ := ξ
  let k := r.trans ((Y.H0.iso a).trans (y.settle.app V))
  refine ⟨(Y.rise.iso k).trans a.symm, ?_⟩
  change (Y.rise.map k.hom ≫ₐ a.inv) ≫ₐ f = _
  -- as in ../../../H0Move
  have full : Y.rise.Full := y.equiv.full.seq (fun _ _ f => ⟨.heart f.untri,rfl⟩)
  obtain ⟨g, hg⟩ := full (a.inv ≫ₐ f)
  rw [Mor.seq_assoc, ← hg, ← AF.map_seq]
  congr 1
  change (_ ≫ₐ _ ≫ₐ (y.settle.app V).hom) ≫ₐ g = _
  have natural : (y.settle.app V).hom ≫ₐ g = _ :=
    (y.settle.hom.natural g).symm
  rw [Mor.seq_assoc, Mor.seq_assoc, natural]
  change r.hom ≫ₐ Y.H0.map a.hom ≫ₐ Y.H0.map (Y.rise.map g) ≫ₐ _ = _
  rw [hg, ← Mor.seq_assoc (Y.H0.map a.hom), ← AF.map_seq, ← Mor.seq_assoc a.hom, a.hom_inv, Mor.aid_seq]
  rfl

namespace Camera

variable (k : Camera e g) (r : Lens g)

def pin (s : Photo f U m) : Mor (k.world s.wire) (O.gen.obj (install O s.tray)) :=
  k.world.map s.ι ≫ₐ (k.anchor s.tray).hom

set_option backward.isDefEq.respectTransparency.types false in
lemma pin_frame (s : Photo f U m) (p) (h) :
    (k.read r p h s.wire).hom ≫ₐ
      (g.Γ p).map (k.pin s) ≫ₐ g.frame (install O s.tray) p h =
    (f.see U).map ((r.photo p h).ι ⊗ₐ s.ι) ≫ₐ
      (f.see U).map ((sign e g).step O.root s.tray p h).hom := by
  rw [pin, AF.map_seq, Mor.seq_assoc, ← Mor.seq_assoc, ← k.natural, Mor.seq_assoc,
    k.anchor_frame, AF.map_seq, ← Mor.seq_assoc, ← AF.map_seq, wl_seq_wr]


lemma on_stage (p) (h : O.fol.roll.live O.root p) (X : f.A U) :
    ∃ V, Nonempty (IsoA ((acFunctor (g.gauge.atEye p)).obj (k.world X)) (g.gauge.Y.rise V)) := by
  obtain ⟨b, hb⟩ := k.billboard
  obtain ⟨r⟩ := hb.rise
  obtain ⟨d⟩ := hb.displays p
  let a := acIso (g.ready.step O.root p h)
  exact ⟨_, ⟨(d.move _ _).symm.trans
    (((b.action.right X).iso a).trans (r.move _ _))⟩⟩

lemma illuminate (p) (h : O.fol.roll.live O.root p) {a}
    (ha : O.fol.roll.live a p) {X} {K}
    (pin : Mor (k.world X) (O.gen.obj a))
    (r : IsoA K (g.Γ p (k.world X))) :
    ∃ b : IsoA (g.gauge.Y.rise K) ((g.gauge.atEye p).obj (k.world X)),
      b.hom ≫ₐ (g.gauge.atEye p).map pin ≫ₐ (g.ready.step a p ha).hom =
      g.gauge.Y.rise.map (r.hom ≫ₐ (g.Γ p).map pin ≫ₐ (g.ready.snap a p ha).hom) := by
  obtain ⟨b,hb⟩ := wax g.ready.tails (k.on_stage p h X) r
    ((g.gauge.atEye p).map pin ≫ₐ (g.ready.step a p ha).hom)
  erw [g.gauge.Y.H0.map_seq, Mor.seq_assoc] at hb
  exact ⟨b,hb⟩

end Camera
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
