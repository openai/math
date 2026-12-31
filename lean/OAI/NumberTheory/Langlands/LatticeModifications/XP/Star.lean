module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Nocturne
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Feed
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Hall
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.BareTriple
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.YawCheck
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.FeedAbacus
public import OAI.NumberTheory.Langlands.LatticeModifications.HallKit
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
import OAI.NumberTheory.Langlands.LatticeModifications.TillLink

/-! # Burning narrow emissions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Supply Emission

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T}
  {b : U.Branch V} {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
  {F : Face} {a : ℚ} {m : S.Records} {n : T.Records}
  {σ : Type} [Fintype σ]

namespace XP

variable {c : Calendar x b y}
  {t : Narrow x} {u : Narrow y} {f : σ → Fee}

variable {k : Shift x b y} {r : ℝ}

open Lab DG _root_.CategoryTheory

def Torches.screen (t : Narrow x) (U : UFrame I) (F : Face) (a : ℚ) (m : S.Records) :
    Emission.Screen (x.lot U F m) (head F a).eff (wedge F a).cone where
  house := (t.scene U F a m).house
  eval := (t.scene U F a m).eval

namespace Shine

variable (h : Shine k p q s F a t u m n r)

abbrev Emits (k : Shift x b y) (F : Face) (a : ℚ) (t : Narrow x) (u : Narrow y)
    (m : S.Records) (n : T.Records) (r : ℝ) (z) :=
  (k.projector F m n).Emits z (t.screen U F a m) (u.screen V F a n) r
    ((k.projector F m n).emit z _ _)

section
variable [Service] [OpenWater] [HarborCore] [Bare.Hand]
    [SwitchgearAPI] [Illumination] [CanvasLaw] [CastLaw] [Test.RFLaw]
variable (z : Seal.Mode) (dense : (t.screen U F a m).Dense z)
include h dense

lemma glows {d : σ → ℕ} {l : Stencil σ (Option F)}
    (g : Shimmer k F a t u m n r d l)
    (covers : l.Covers (wedge F a).cone)
    (enters : l.route.Enters (orthant σ) (wedge F a).cone) :
    Emits k F a t u m n r z := by
  obtain ⟨sp⟩ := g.splice h
  have ad := h.toAir.tailwind.admits
  have plug := h.toAir.plugged
  have w := g.aligns h ad sp
  have l := h.left.life.polished
  have r := h.right.life.polished
  have L := (h.left.monitor g.left).eye.scales.one_seq plug.flash.left_scales
  have R := (h.right.monitor g.right).eye.scales.one_seq
    (Flash.right_scales b (y.lot V F n).H)
  refine Projector.ignite_common (H := Flash.combined b (y.lot V F n).H)
    dense (r.valid.ready.seated z)
    (l.valid.bench z) (r.valid.bench z)
    (l.feeds z g.left) (r.feeds z g.right)
    (g.left.high l.toStocked enters) (g.right.high r.toStocked enters)
    covers ad L one_pos R one_pos
    (sp.subYoke _ _ _ _ _ w) ?_
  simp

lemma emits [PairMintLaw] [Forge.DialLaw] :
    Emits k F a t u m n r z := by
  have g := h.left.choose_spec
  have p := g.lit.pos
  have ne := g.age.nonempty
  obtain ⟨i⟩ := h.shimmer (fan_live g.lit.unary p)
  exact h.glows z dense i (fan_covers ne p) (fan_enters ne p)
end

def Bright (t : Narrow x) (U : UFrame I) (F : Face) (a : ℚ) (m : S.Records) (z) :=
  ∀ j, ∃ i, ∀ r, Nonempty
    (((t.screen U F a m).gen z).obj (j,r) ≅ ((t.screen U F a m).key z).obj (i,r))

include h
lemma fly [Service] [HallLaw] [SealLaw] [BareLaw] (c z)
    (e : Emits k F a t u m n r z)
    (w : Bright t U F a m z) :
    BP.Fly c (railPath F) (t.gadget U F a m z) (u.gadget V F a n z)
      ((bareDepot K c).emit k F m n) r := by
  let G := (k.projector F m n).emit z (t.screen U F a m) (u.screen V F a n)
  have g := h.toAir.emits c
  have escort : BP.Escort c (railPath F) (t.gadget U F a m z) (u.gadget V F a n z)
      ((bareDepot K c).emit k F m n) G r := by
    refine ⟨h.left.valid c z,h.right.valid c z,g.shows,⟨r,e.shows⟩,?_⟩
    exact g.checkAcross_yaw (h.toAir.src_dense c).detects e
      (relief.reindex 0 (fun _ _ => le_rfl))
  refine .forth escort ?_
  rintro _ _ ⟨⟨j,r⟩,⟨j',s⟩,p,rfl,rfl⟩
  change j = j' at p
  subst j'
  obtain ⟨i,key⟩ := w j
  have e := e.carries.some
  refine ⟨_,_,?_,⟨G.h.mapIso (key r).some ≪≫ e.iso (i,r)⟩,
    ⟨G.h.mapIso (key s).some ≪≫ e.iso (i,s)⟩⟩
  refine ⟨_,_,?_,rfl,rfl⟩
  rfl

end Shine

lemma Torches.Backed.fertile [Service] [CanvasLaw] [CastLaw]
    (g : t.Backed U F a m p s) (z) : (t.screen U F a m).Fertile z :=
  let P := g.life.polished.toProduction
  ⟨P.valid.ready, P.valid.tiny z, P.quiet z, P.plants z⟩

lemma edge_basic (x : Years K S) (m : S.Records) (F : Face)
    (v : x.scenery.Valid U) :
    (x.lot U F m).hedge.Basic :=
  ⟨Filter.Eventually.of_forall fun i =>
    ⟨Guard.coherent_any, Guard.safeRank_any (x i).lamp.eye⟩, v.regionSeed⟩

omit [Serre.Available] in
lemma shineLaw [Service] [OpenWater] [HarborCore] [Bare.Hand]
    [SwitchgearAPI] [Illumination] [CanvasLaw] [CastLaw] [Test.RFLaw]
    [PairMintLaw] [Forge.DialLaw] [HallLaw] [SealLaw] [BareLaw] :
    ShineLaw where
  forth {K} _ _ {I J U V S T x y b k p q s F a t u m n r} c z h := by
    have P := h.left.fertile z
    have v : (x.lot U F m).Varied :=
      ⟨h.ignited.wide, edge_basic _ _ _ h.left.choose_spec.age.scenery⟩
    refine h.fly c z (h.emits z (P.dense v)) ?_
    intro i
    obtain ⟨j,-,⟨w⟩⟩ := P.same_col v i
    exact ⟨j,fun r => ⟨Graph.Rep.isoAt w.symm r⟩⟩

end XP
end OAI.NumberTheory.Langlands.LatticeModifications
