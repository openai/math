module

public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.BeamLink.Prism
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Easel
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Level
import OAI.NumberTheory.Langlands.PairSamples

/-!
# Row reading in a focused atelier
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open _root_.CategoryTheory Cache

set_option autoImplicit false

variable [Serre.Available.{0}] [Db.Law] {F : Face}
  {O : Objective (f.years I) U F m}

namespace Focus

variable (g : Focus O)

abbrev Y := g.gauge.Y
abbrev sight : O.fol.studio.Sightline O.L O.c g.gauge.ink :=
  g.ready.chart
abbrev Lamp := O.fol.studio.BeamLink g.l.view O.L O.c g.Y

lemma lamp [CanvasLaw] (s : g.Sharp) {k} (v : O.fol.studio.Valid O.L k) :
    Nonempty g.Lamp :=
  Studio.beamLink v s.scale g.ready.tails.toGood _

lemma solid (p) {X K}
    (i : (g.gauge.atEye p).obj X ≅ g.Y.up.obj K) :
    Above (g.Γ p) 0 X ∧ Below (g.Γ p) 0 X := by
  let y := g.ready.tails
  have u := y.metal.integral.pure_iHeart (g.Y.lift K)
  let P := g.Y.metal.price
  exact ⟨(y.zeroth.ge_pre (g.exact p)).mpr (fun _ h => P.high_iso (u.1 h) i.symm),
    (y.zeroth.low_pre (g.exact p)).mpr (P.low_iso u.2 i.symm)⟩

variable {g} {p : O.Token}

private def lo {X K} (i : (g.gauge.atEye p).obj X ≅ g.Y.up.obj K) :
    IsoA (g.Γ p X) K :=
  (g.Y.H0.iso (acIso i)).trans (g.ready.tails.settle.app _)

set_option backward.isDefEq.respectTransparency.types false in
private lemma lo_pin {X X' K K' V}
    {d : Mor (X : O.C.ac) X'} {u : Mor (K : f.E U) V} {l : Mor K' V}
    (i : (g.gauge.atEye p).obj X ≅ g.Y.up.obj K)
    (j : (g.gauge.atEye p).obj X' ≅ g.Y.up.obj K')
    (h : i.hom ≫ g.Y.up.map u = (g.gauge.atEye p).map d ≫ j.hom ≫ g.Y.up.map l) :
    (lo i).hom ≫ₐ u = (g.Γ p).map d ≫ₐ (lo j).hom ≫ₐ l := by
  let L := g.Y.H0
  let k := g.ready.tails.settle
  have sq : i.hom ≫ₐ g.Y.rise.map u =
      (acFunctor (g.gauge.atEye p)).map d ≫ₐ j.hom ≫ₐ g.Y.rise.map l := h
  have n {A} (t : Mor A V) :
      (k.app A).hom ≫ₐ t = L.map (g.Y.rise.map t) ≫ₐ (k.app V).hom := (k.natural t).symm
  change (L.map i.hom ≫ₐ (k.app K).hom) ≫ₐ u =
    L.map _ ≫ₐ (L.map j.hom ≫ₐ (k.app K').hom) ≫ₐ l
  rw [Mor.seq_assoc, Mor.seq_assoc]
  erw [n u, n l]
  erw [← Mor.seq_assoc (L.map i.hom), ← AF.map_seq, sq,
    AF.map_seq, AF.map_seq, Mor.seq_assoc, Mor.seq_assoc]
  rfl

variable {e : Spool f U} (k : Camera e g)
  {X : f.A U} {a : O.Seed} {M : f.E U}
  (pin : Mor (k.world X) (O.gen.obj a))
  (h : O.fol.roll.live a p)
  (link : Mor (g.l.view (O.fol.roll.obj a p)) M)
  (b : g.Lamp)

/-- To activate the Salary law, recognize the pin in the focused heart. -/
lemma track (hroot : O.fol.roll.live O.root p)
    {K} (r : IsoA K (g.Γ p (k.world X))) (u : Mor K M)
    (stamp : r.hom ≫ₐ (g.Γ p).map pin ≫ₐ (g.ready.snap a p h).hom ≫ₐ link = u) :
    let seen := (O.fol.studio.relight g.l.view).seen O.L O.c g.Y p
    ∃ j : seen.obj (b.F.obj (k.world X)) ≅ g.Y.up.obj K,
      j.hom ≫ g.Y.up.map u = seen.map (b.aim pin) ≫
        ((b.lit g.sight).iso a p h).hom ≫ g.Y.up.map link := by
  obtain ⟨i, hi⟩ := k.illuminate p hroot h pin r
  refine b.track g.sight pin h (g.Y.up.map link) (g.Y.up.map u)
    ⟨i.hom,i.inv,i.hom_inv,i.inv_hom⟩ ?_
  change i.hom ≫ₐ (g.gauge.atEye p).map pin ≫ₐ (g.ready.step a p h).hom ≫ₐ
    g.Y.rise.map link = g.Y.rise.map u
  erw [← Mor.seq_assoc ((acFunctor (g.gauge.atEye p)).map pin), ← Mor.seq_assoc,
    hi, ← AF.map_seq, Mor.seq_assoc, Mor.seq_assoc, stamp]

variable {Z : Type}

/-- Verifying a Salary law emission at a packet. -/
lemma read
    {T} (cash : Z → (b.F.obj (k.world X) ⟶ T))
    {Y₀} (d : Z → Mor (k.world X) Y₀)
    (j : b.F.obj Y₀ ≅ T)
    (hj : ∀ z, b.F.map (d z) ≫ j.hom = cash z)
    (w : Row Z (f.E U)) (u : Mor w.src M)
    (issued :
      let seen := (O.fol.studio.relight g.l.view).seen O.L O.c g.Y p
      ∃ i : (Row.mk _ _ cash).map seen ≅ w.map g.Y.up,
        i.hom.src ≫ g.Y.up.map u = seen.map (b.aim pin) ≫
          ((b.lit g.sight).iso a p h).hom ≫ g.Y.up.map link)
    (mono : u.Monic)
    (r : IsoA w.src (g.Γ p (k.world X)))
    (stamp : r.hom ≫ₐ (g.Γ p).map pin ≫ₐ (g.ready.snap a p h).hom ≫ₐ link = u) :
    (Above (g.Γ p) 0 Y₀ ∧ Below (g.Γ p) 0 Y₀) ∧
    ∃ t : IsoA (g.Γ p Y₀) w.tgt,
      ∀ z, r.hom ≫ₐ (g.Γ p).map (d z) ≫ₐ t.hom = w.cash z := by
  obtain ⟨i,hi⟩ := issued
  obtain ⟨v,hv⟩ := b.read g.sight pin h _ cash (d := d) j hj _ _ i hi
  let s : (g.gauge.atEye p).obj (k.world X) ≅ g.Y.up.obj w.src := Row.srcIso v
  let t : (g.gauge.atEye p).obj Y₀ ≅ g.Y.up.obj w.tgt := Row.tgtIso v
  have sq : (lo (g := g) (p := p) s).hom ≫ₐ u =
      (g.Γ p).map pin ≫ₐ (g.ready.snap a p h).hom ≫ₐ link :=
    lo_pin s (g.ready.step a p h) hv
  have eq : r.hom ≫ₐ (lo s).hom = aid _ := by
    apply mono.cancel.mp
    rw [Mor.seq_assoc, sq, stamp, Mor.aid_seq]
  refine ⟨g.solid p t, lo t, fun z => ?_⟩
  have comm : (lo s).hom ≫ₐ w.cash z =
      (g.Γ p).map (d z) ≫ₐ (lo t).hom ≫ₐ aid _ :=
    lo_pin s t (by
      change _ = _ ≫ _ ≫ g.Y.up.map (𝟙 _)
      erw [g.Y.up.map_id, Category.comp_id]
      exact (v.hom.comm z).symm)
  rw [Mor.seq_aid] at comm
  rw [← comm, ← Mor.seq_assoc, eq, Mor.aid_seq]

end Focus
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
