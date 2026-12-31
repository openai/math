module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Solarium
public import OAI.NumberTheory.Langlands.Simulcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareBase
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.SpanPair

/-! # Check across a scan; carriers -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open Supply PIT Emission DG _root_.CategoryTheory Lab Probe

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I : Type} {U : UFrame I}
    {J : Type} {W : UFrame J} {H : J → Type} {Z : ∀ i, UFrame (H i)}
    {S : Theme I} {x : Years K S} {π : (W.bind Z).Reindex U}
    {F : Face} {a : ℚ} {t : Narrow x} {m : S.Records}
    {p : x.Buttons} {s : ℕ → ℕ}
    {z : Seal.Mode}

open Torches

abbrev pool (π : (W.bind Z).Reindex U) (t : Narrow x) (F : Face) (a : ℚ)
    (m : S.Records) (z : Seal.Mode) :=
  Catalog.family W (fun i => (rowScene π t F a m i).sec z)

def Spans (π : (W.bind Z).Reindex U) (t : Narrow x) (F : Face) (a : ℚ)
    (m : S.Records) (z : Seal.Mode) :=
  let X := (t.scene U F a m).gen z
  ∀ v, ∃ w, ∀ c, Nonempty (X.obj (v,c) ≅
    X.obj (((x.clips π F m).forget (head F a).eff).obj (w,c)))

local notation "cp" => x.clips π F m
local notation "fg" => Clippings.forget cp (Heading.eff (head F a))
local notation "da" => Clippings.lift cp (Heading.eff (head F a))
local notation "fm" => pool π t F a m z


lemma Casts.piece {G} (h : Casts π t F a m z G) (v) :
    ∃ y : (fm).bup.pre.Obj,
      Nonempty ((fm).bup.q.obj y ≅ G.obj (((t.scene U F a m).gen z).obj ((fg).obj v))) ∧
      ∀ i hit, Nonempty (y.1 i ≅ ((rowScene π t F a m i).gen z).obj ((da i).obj v hit)) := by
  obtain ⟨y,k,l⟩ := h.issues
  refine ⟨y.obj v, ⟨Graph.Rep.isoAt l.some v⟩, fun i hit =>
    ⟨Graph.Rep.isoAt (k i).some v ≪≫ (da i).iso _ v hit⟩⟩

lemma Casts.carries {G} (h : Casts π t F a m z G)
    (k : (cp).Valid) (span : Spans π t F a m z) :
    ∀ y y', (t.gadget U F a m z).twins y y' →
      BP.Paired W (pods π F a t m z) (G.obj y) (G.obj y') := by
  rintro _ _ ⟨⟨v,c⟩,⟨v',d⟩,e,rfl,rfl⟩
  change v = v' at e
  subst v'
  obtain ⟨w,r⟩ := span v
  obtain ⟨g,lg,ig⟩ := h.piece (w,c)
  obtain ⟨f,lf,if_⟩ := h.piece (w,d)
  refine ⟨g,f,⟨lg.some ≪≫ G.h.mapIso (r c).some.symm⟩,
    ⟨lf.some ≪≫ G.h.mapIso (r d).some.symm⟩,?_⟩
  filter_upwards [(k.total (head F a).eff).ok (w,c)] with i hit
  refine ⟨_,_,⟨_,_,?_,rfl,rfl⟩,ig i hit,if_ i hit⟩
  rfl

lemma Casts.white {G} (h : Casts π t F a m z G)
    (k : (cp).Valid) (v : (fm).bup.Valid) :
    (fm).Samples ((cp).lift F.plainHead.eff)
      ((t.gadget U F a m z).g.pre ((cp).forget _))
      (fun i => (pods π F a t m z i).g) G := by
  let u : ((cp).grove.seeds F.plainHead.eff).Map ((cp).grove.seeds (head F a).eff) :=
    (Graph.Map.id _).box (relief.reindex 0 (fun _ _ => le_rfl))
  have e : ((cp).forget F.plainHead.eff).comp (t.entrance U F a m) = u.comp (fg) := by
    unfold Clippings.forget entrance u
    erw [Graph.Map.box_comp,Graph.Map.box_comp]
    rfl
  have pre := congrArg ((t.scene U F a m).gen z).pre e
  change (t.gadget U F a m z).g.pre _ =
    (((t.scene U F a m).gen z).pre (fg)).pre u at pre
  rw [pre]
  refine h.samples.restrict v u (k.total _) (k.total _) (.of_forall fun i =>
    ⟨(fun _ _ _ => Iso.refl _),?_⟩)
  intro _ _ e _ _ _ _ _ _
  cases e <;> exact (Category.comp_id _).trans (Category.id_comp _).symm

omit [Serre.Available] in
private lemma shows {ι : Type} {L : Lab ι} {A B : L.Venue} {φ : A.C ⟶ B.C}
    (p : A.Passport B (.id _) 1 φ) (u : A.Staffed) (v : B.Staffed) :
    BP.Shows φ 1 := by
  intro z hz
  refine p.shows u.bench v.bench hz ?_
  exact Chart.Redeems.self hz

namespace Spread

variable (g : Spread π p s F a t m)
include g
variable [Service] [CanvasLaw] [CastLaw] [DayLaw]

lemma batch (c z) :
    Scene.Batch W _ c (fun i => (pods π F a t m z i).V) (railPath F)
      (fun i => (pods π F a t m z i).g) where
  source := ⟨g.ci,inferInstance,_,g.rows.mono fun _ h => h.bench c⟩
  target := ⟨g.ci,inferInstance,_,g.right.mono fun _ h => h.life.polished.valid.bench z⟩
  safe := (g.left.valid c z).license.safe
  ready := g.right.mono fun _ h => (h.valid c z).ready
  sold := ⟨1,g.right.mono fun _ h => (h.valid c z).sold⟩

lemma takes [BareLaw] [SealLaw] [BookLaw]
    (c) {G} (h : Casts π t F a m z G)
    (k : (cp).Valid) (span : Spans π t F a m z)
    (r : ((x.scene U F m).gen c).ResolvesPair (t.gadget U F a m z).g ((cp).forget _)) :
    BP.Takes c (railPath F) (t.gadget U F a m z) W (pods π F a t m z)
      ((bareDepot K c).scan x π F m) G 1 := by
  have bat := g.batch c z
  have left := g.left.valid c z
  have e := (BareLaw.valid K c).sampled g.toChoir
  refine ⟨left,bat,shows e.toPassport left.staffed bat.source.mix,
    ⟨_,shows h.toPassport left.license.toStaffed bat.target.mix⟩,
    ?_,h.carries k span⟩
  -- Replay: both routes carry the clip generators by sampling.
  -- Agreement there extends to all generators by the joint solution.
  intro V v _ _ _ _ j l i
  have u := k.total F.plainHead.eff
  have b := (e.samples.via u v l).row u v i
  have y := (h.white k bat.target.stock.inPrint.valid).via u v j
  obtain ⟨w, _⟩ := r.extend_iso (b.unique v y).some
  exact left.ready.check_of_match w

end Spread
end OAI.NumberTheory.Langlands.LatticeModifications.XP
