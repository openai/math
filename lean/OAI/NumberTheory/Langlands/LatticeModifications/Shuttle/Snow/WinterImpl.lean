module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Twin
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Winter
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Token
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Postage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.Price.Regular
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-!
# Winter: joint displays and receipts

Finishes P4 §§72–73 incarnation of the cut lift (also P5 face entry),
at bare Years.

Dials = Atlas ruler inventories (certified by `Twin`). Need to connect
the generation sweeps to actual rulers. Pick the mint sending output reader
into the price used by thermal propagation; obtain solo and joint lights
by calibration (`Licensed`). Their probes/contractions give the target
displays. The receipt says what each seed actually displays, on the White
line domain. We use the receipt at chosen total cost and only for bounded
readings; its witness for arrows intertwines evaluation at both endpoints
when both receipts apply.

Combined with the geometric sweep theorem (`Beacon`), that's enough to
show Winter. Ticket closure elsewhere uses this on boxes and translated
sites to conclude the generation theorem.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow

open Supply Filter PIT Quilt _root_.CategoryTheory DG
open scoped Ac

/-! ## View-coating packet prints -/

section
open Matches Month
variable {I : Type} {M : Machine I} {U : UFrame I} {v : Viewer M}

variable {p q : Post M}

private lemma flood_eval (v : Viewer M) (f : MX M p q) (i) :
    (flood v f i).eval = v.map f i :=
  silk_eval ..

private lemma fire_zero {g : Link v p q} (h : ∀ᶠ i in U.f, g i = 0) :
    fire U g = 0 := by
  let z : peek U v p ⟶ peek U v q := 0
  refine Month.ext ?_
  change ∀ᶠ i in U.f, ink (fire U g) i = ink z i
  have t := ink_add z z
  rw [show z+z=z from add_zero _] at t
  filter_upwards [ink_jot (peek U v p) (peek U v q) (fun i => (g i).eval),h,t] with i k l b
  rw [fire, k,l,Mat.eval_zero]
  exact (add_right_inj (ink z i)).mp ((add_zero _).trans b)

variable [Db.Law]
variable {X Y : (vista U v).Obj}

lemma stroke_zero {g : Link v p q} (h : ∀ᶠ i in U.f, g i = 0)
    (b : Print U v p X) (c : Print U v q Y) :
    Stroke b c g 0 := by
  simp [Stroke, fire_zero h]

variable [Serre.Available.{0}] [RoofLaw] [BUP.Law] [U.CI]

variable (U v)
abbrev coated (p : Post M) : (vista U v).Obj :=
  (Matches.flash U (LampYear v)).obj ((U.ranked _).totalObj (peek U v p).val)

abbrev coating (f : MX M p q) : coated U v p ⟶ coated U v q :=
  (Matches.flash U (LampYear v)).map ((U.ranked _).totalMap _ _ (v.map f))

variable {U v}

def coat (h : Quilt.Clear U v p) (i : X ≅ coated U v p) :
    Print U v p X :=
  ⟨h, (i ≪≫ tint h).symm⟩

omit [Db.Law] [Serre.Available] [RoofLaw] [BUP.Law] in
private lemma chain {C : Type} [Category.{0} C] {x y u w a b : C}
    {i : x ≅ u} {j : y ≅ w} {k : u ≅ a} {l : w ≅ b}
    {f : x ⟶ y} {g : u ⟶ w} {h : a ⟶ b}
    (r : f ≫ j.hom = i.hom ≫ g) (s : g ≫ l.hom = k.hom ≫ h) :
    h ≫ (j ≪≫ l).inv = (i ≪≫ k).inv ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, Iso.trans_hom, Iso.trans_hom,
    Category.assoc, ← s, ← Category.assoc, ← r, Category.assoc]

lemma coated_stroke {h : Quilt.Clear U v p} {k : Quilt.Clear U v q}
    {i : X ≅ coated U v p} {j : Y ≅ coated U v q}
    (f : MX M p q) {u : X ⟶ Y}
    (e : u ≫ j.hom = i.hom ≫ coating U v f) :
    Stroke (coat h i) (coat k j) (flood v f) u := by
  have t : fire U (flood v f) = jot (peek U v p) (peek U v q) (v.map f) :=
    congrArg _ (funext (flood_eval v f))
  unfold Stroke
  rw [t]
  exact chain e (tint_map h k (v.map f))

end

/-! ## Ice print-roll -/

section
open Emission
variable {I T : Type} [SmallCategory T]
variable {M : Machine I} {H : Hedge M} {v : Viewer M}
variable (μ : Stamp M) (r : Reel M T) (fee : T → Qty)

variable [Db.Law]

abbrev film (c : Raw H v) (t : T) := (tag μ c).mul (r.packet t)

def legal (c : Raw H v) (t : T) := H.st.F.White (0 + c.grain.width + fee t)

def sharp (c : Raw H v) (t : T) :=
  legal fee c t ∧ Quilt.Clear H.st.U v (film μ r c t)

/-- Printouts at a single raw seed, on sharp film (safe width and bounded). -/
structure Still (c : Raw H v) (F : T ⥤ (vista H.st.U v).Obj) where
  face (t) (a : sharp μ r fee c t) :
    Print H.st.U v (film μ r c t) (F.obj t)
  edge {t u} (f : t ⟶ u) a b :
    Stroke (face t a) (face u b) (Link.wl (flood v (r.map f)) _) (F.map f)

/-- Printouts functorial also across bare arrows. -/
structure Photo (L : Raw H v ⥤ T ⥤ (vista H.st.U v).Obj) where
  atSeed c : Still μ r fee c (L.obj c)
  stitch {c c'} (f : c ⟶ c') t a b :
    Stroke ((atSeed c).face t a) ((atSeed c').face t b)
      ((ribbon μ f).wr _) ((L.map f).app t)

variable [Serre.Available.{0}] [RoofLaw] [BUP.Law] [H.st.U.CI]

variable (H v)

/-- Raw roll with slot edges given by coated bare shots. -/
def frostogram : Roll H.grove.graph T (vista H.st.U v).Obj where
  live i := legal fee ((caught H v).obj i)
  obj i t := coated _ _ (film μ r ((caught H v).obj i) t)
  map _ _ _ f := coating _ _ ((r.map f).wl _)
  stroke e t := coating _ _ ((e.shoot.mx.wl μ.batch).wr (r.packet t))

variable {H v μ r fee}

def stillOf {c : Raw H v} {F : T ⥤ (vista H.st.U v).Obj}
    (w : (frostogram H v μ r fee).Vertex F (index c)) :
    Still μ r fee c F where
  face t a := coat a.2 (w.iso t a.1)
  edge f a b := (coated_stroke (h := a.2) (k := b.2) ((r.map f).wl _) (w.naturality f a.1 b.1)).agree
    (Eventually.of_forall fun _ => flood_wl ..)

/-- To upgrade stills to photo, enough to check compatibility across
raw catches (as in that roll's `Frame`). Every nonzero raw arrow is hit. -/
def photoOf (h : Hinged H v) {L : Raw H v ⥤ T ⥤ (vista H.st.U v).Obj} [L.Additive]
    (w : (frostogram H v μ r fee).Frame ((caught H v).post L)) :
    Photo μ r fee L where
  atSeed c := stillOf (w.vertex (index c))
  stitch {c c'} f t a b := by
    by_cases hf : f = 0
    · rw [hf, Functor.map_zero]
      refine stroke_zero ?_ _ _
      show ∀ᶠ i in H.st.U.f,
        ((Yard.beam (0 : c ⟶ c') i).wl (μ.batch i)).wr (r.packet t i) = 0
      filter_upwards [beam_zero c c'] with i e
      rw [e]
      apply (show ∀ {G : Type} [AddCommGroup G] (z : G), z + z = 0 + z → z = 0 from
        fun _ => add_right_cancel)
      rw [← Mat.wr_add, ← Mat.wl_add,zero_add,zero_add]
    obtain ⟨g,rfl⟩ := h.onto (Yard.forward hf) f
    refine (coated_stroke (h := a.2) (k := b.2) ((g.shoot.mx.wl μ.batch).wr (r.packet t))
      (@w.naturality (index c) (index c') g t a.1 b.1)).agree ?_
    filter_upwards [Posted.edge (a := c) (b := c') g] with i e
    erw [flood_wr,flood_wl,e]
    rfl

end

/-! ## Dispatching thermometer reels -/

section
open Probe
variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
variable [Db.Law] [RoofLaw] [BUP.Law]

variable {σ : Type}

section
variable (U : UFrame I) [U.CI] (v : Viewer M) (d : σ → ℕ)

abbrev lakeLine :
    (Probe.cat ℚ d (weather U v).sea).Obj ⥤ Line ℚ d ⥤ (vista U v).Obj :=
  (panel ℚ d _).flip ⋙ act (weather U v).arch.h _

lemma lakeLine_add (z) : ((lakeLine U v d).obj z).Additive :=
  inferInstanceAs (lines z ⋙ (weather U v).arch.h).Additive

omit [Db.Law] [RoofLaw] [BUP.Law] in
private lemma flipAct {C D E Z : Type} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    [Category.{0} Z] [Preadditive D] [Preadditive E] [Preadditive Z]
    (f : C ⥤ D ⥤ E) (g : E ⥤ Z) [g.Additive] (h : ∀ t, (f.obj t).Additive) :
    (f.flip ⋙ act g _).Additive := by
  constructor
  intro X Y a b
  ext t
  exact ((f.obj t) ⋙ g).map_add (f := a) (g := b)

lemma lakeLine_additive : (lakeLine U v d).Additive :=
  flipAct _ _ fun t => inferInstanceAs (Probe.eval ℚ d _ t.level).Additive

lemma lakeLine_long (z) :
    Long (SubLine.inc d _ ⋙ (lakeLine U v d).obj z) :=
  Long.post (X := (ray d _ _).obj z) ⟨z,⟨Iso.refl _⟩⟩ (weather U v).arch

end

variable [H.st.U.CI]

variable {D : DGCat.{0}} {d : σ → ℕ}
variable (j : (cpx (Raw H v) ⇉ D).Obj)
variable (Ω : (D ⇉ Probe.cat ℚ d (weather H.st.U v).sea).Obj)

abbrev dispatch := cpx.ι _ ⋙ j.h ⋙ Ω.h ⋙ lakeLine H.st.U v d

lemma dispatch_additive : (dispatch j Ω).Additive := by
  have := lakeLine_additive H.st.U v d
  unfold dispatch
  infer_instance

lemma dispatch_add (c) : ((dispatch j Ω).obj c).Additive := lakeLine_add ..

end

/-! ## Reading a joint dial -/

section
open Probe AxisSum
variable {σ : Type} (d : σ → ℕ) (s : Set (σ → ℚ))

section
variable {C : Type} [Category.{0} C]

abbrev sideL (y : Pole d) := SubLine.inc d s ⋙ lineL d d y.level
abbrev sideR (x : SubLine d s) := SubLine.inc d polar.set ⋙ lineR d d x.level

abbrev cross (x : SubLine d s) (y : Pole d) := (sideR d s x).obj y

abbrev pane (L : Line ℚ (Sum.elim d d) ⥤ C) :=
  pairedLine d s polar.set ⋙ act L _

variable {S : Type} [Category.{0} S]

abbrev Split (L : S ⥤ Line ℚ (Sum.elim d d) ⥤ C) :=
  (pairedLine d s polar.set ⋙ act L.flip _ ⋙ flipFunctor ..).flip

variable [Preadditive C] (L : Line ℚ (Sum.elim d d) ⥤ C) (a : L.Additive)
include a

lemma pane_add (x) : ((pane d s L).obj x).Additive :=
  inferInstanceAs (sideR d s x ⋙ L).Additive

lemma pane_additive : (pane d s L).Additive := by
  constructor
  intro _ _ f g
  ext y
  exact (sideL d s y ⋙ L).map_add (f := f) (g := g)
end

private lemma side_long {C : DGCat.{0}} (z : (Probe.cat ℚ (Sum.elim d d) C).Obj) (x) :
    Long (sideR d s x ⋙ lines z) := by
  rw [sideR,Functor.assoc,← lines_resR]
  exact ⟨(resR d d x.level C).obj z,⟨Iso.refl _⟩⟩

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
variable [Db.Law] [RoofLaw] [BUP.Law] [H.st.U.CI]
variable {A : Face} {D : DGCat.{0}} {d : A → ℕ}
variable (j : (cpx (Raw H v) ⇉ D).Obj)
variable (Ω : (D ⇉ Probe.cat ℚ (Sum.elim d d) (weather H.st.U v).sea).Obj)

lemma eve_long (t c x) : Long (((eve j Ω t).obj c).obj x) :=
  (side_long d t (Ω.ob (j.ob ((cpx.ι _).obj c))) x).post (weather H.st.U v).arch

lemma split_dispatch (t) : Split d t (dispatch j Ω) = eve j Ω t := rfl

end

/-! ## Dials from atlas pairs -/

section year
open Probe Emission
variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable [Serre.Available.{0}] {x : Years K T} {U : UFrame I}
variable {p : x.Buttons} {s : ℕ → ℕ} {d : Deck U} {F A : Face} {m : T.Records}

omit [Serre.Available] in
lemma flood_bank {M : Machine I} (v : Viewer M)
    {p q : Post M} {r} {f : MX M p q} (h : f.Uses U r) :
    ∀ᶠ i in U.f, Banked (v.lamp i).eye.store (r i) (flood v f i) :=
  Eventually.mono h fun i k j l => (v.lamp i).eye.supports_map (k (v.mask i) j l)

structure Needle (h : x.Age U p s d F m) (P : x.Daywheel p s m A) : Prop where
  solo : Twin.Solo U F P
  live : P.atlas.Ready (x.edict m U F) 0 (fun a => (A.rays a).path) (A.window F)
  uses {y z : A → ℚ} (f : bundle (A.degrees s) y ⟶ bundle _ z) : (P.atlas.arrow f).Uses U ⊥

namespace Needle
variable {P R : x.Daywheel p s m A}

lemma first (h : x.Age U p s d F m) (k : Twin.Cert U F P R) : Needle h P :=
  ⟨k.first,k.couple.left,k.couple.uses_left⟩

lemma second (h : x.Age U p s d F m) (k : Twin.Cert U F P R) : Needle h R :=
  ⟨k.second,k.couple.right,k.couple.uses_right⟩

variable {h : x.Age U p s d F m} (n : Needle h P)
include n

/-- Dials translating custody through year packets. -/
def staff (u) : Staff U (x.viewer m) (A.degrees s) u where
  tile z := P.atlas.box z.level
  line _ _ t := flood _ (P.atlas.arrow t.edge)
  id z := by
    rw [Monom.edge_id]
    exact (flood_same _ (n.live.id z.level)).mono fun i t => t.trans (flood_id _ i)
  comp _ _ _ t b := by
    rw [Monom.edge_comp]
    exact (flood_same _ (n.live.seq t.edge b.edge)).mono fun i u => u.trans (flood_seq ..)
  clear _ _ t := flood_bank _ (n.uses t.edge)

lemma patch : Patch (m.station U F) P.atlas.whole :=
  ⟨n.solo.usage.toAllowed,n.solo.usage.spare⟩

lemma air (z) : Air (m.station U F) (P.atlas.box z) P.atlas.whole (A.extend z) := by
  let e := x.edict m U F
  let t := e.packet_parcel (n.live.packet z)
  refine ⟨⟨n.patch,?_⟩,?_⟩
  · filter_upwards [n.live.footprint z,t.term] with i f g j
    refine ⟨_,((P.atlas.box z).subset_use i j).trans f,by simpa using! (g j).1,
      (g j).2.trans ?_⟩
    exact congrArg (fun a => a.year i) (P.tag (bundle (A.degrees s) z))
  · rw [← n.live.rank z]
    exact t.tends

def dial : Dial (x.garden U F m) (x.viewer m) (A.degrees s) where
  w := n.staff
  foot := P.atlas.whole
  air _ z := n.air z.level
  patch := n.patch
  fresh _ a := by
    filter_upwards [n.solo.usage.roles,a.usage.roles,h.scenery.roles_disjoint] with i k l dj
    exact Finset.disjoint_left.mpr fun _ t r => Set.disjoint_left.mp dj (l _ t) (k _ r)

end Needle

/-! ## Looking glass -/

variable [Db.Law] [RoofLaw] [BUP.Law] [PricingAPI]
local notation "H" => x.garden U F m
local notation "v" => x.viewer m

local notation "j" => x.matrix U F m
local notation "V" => x.venue U Seal.Mode.direct F m
local notation "B" => Theme.Show.bill (x.stage U) F m
local notation "bay" => weather U (v)

variable [U.CI]

section
variable (x U F m)

abbrev border : (H).grove.graph.Map (B).seeds :=
  Graph.row _ _ (0 : Idle)

abbrev gallery : (H).grove.graph.Rep (V).C.Obj :=
  ((x.scene U F m).gen .direct).pre (border x U F m)

def Visible :=
  Hinged (H) (v) ∧ ReadsRaw (gallery x U F m) (j)

variable {σ : Type} [Fintype σ]

abbrev Glass (t : σ → ℕ) := ((V).C ⇉ Probe.cat ℚ t (bay).sea).Obj

variable {x U F m} {t : σ → ℕ}

def Splendid (path : (σ → ℂ) → F → ℂ) (Ω : Glass x U F m t) :=
  ∀ ⦃ζ z⦄, ζ ∈ upper → (V).P.Redeems (path ζ) z →
    ((V).P.price z).Display (spring (bay) t ζ) Ω.h

local notation "Y" => Matches.token U (LampYear (v))

variable {path : (σ → ℂ) → F → ℂ}

omit [RoofLaw] in
private lemma pretty {L : Light (V).C (Y).metal t}
    (e : Twin.Redeemable x U F m path 1 L) : Splendid path (show Glass x U F m t from L.rep) :=
  fun _ _ hz k => DMap.shows_one.mp ((e hz k).shows Matches.token_good.metal)

variable {G : Graph} {f : G.Map (x.garden U F m).grove.graph}
variable {ν : Stamp (x.machine m)}
variable {q : Ruler (x.machine m) Idle (Line ℚ t)}

abbrev toll (q : Ruler (x.machine m) Idle (Line ℚ t)) := fun a => (q.tag a).width

variable (ν q f) in
abbrev Receipt (Ω : Glass x U F m t) :=
  ((frostogram (H) (v) ν q.reel (toll q)).pre f).Frame
    (((gallery x U F m).pre f).post (Ω.h ⋙ lakeLine U (v) t))

/-- A license provides prices and a receipt (frame on any patch admitting the stamp). -/
lemma lookingGlass {w} (lic : Twin.Licensed x U F m q path w)
    (p : (Abacus.mk ν q).Placed (B) 1 (f.comp (border x U F m))) :
    ∃ Ω : Glass x U F m t, Splendid path Ω ∧ Nonempty (Receipt f ν q Ω) :=
  let ⟨_,a,⟨b⟩⟩ := lic.prize p («Y» := Y) Matches.token_good
  ⟨_,pretty a,⟨b.post (bay).arch.h⟩⟩

lemma fullLooking {w}
    (h : x.Age U p s d F m) (vis : Visible x U F m)
    (mark : x.AtMark U m F 1 ν) (lic : Twin.Licensed x U F m q path w) :
    ∃ Ω : Glass x U F m t, Splendid path Ω ∧
      Nonempty (Photo ν q.reel (toll q) (dispatch (j) Ω)) := by
  have e := mark.placed h lic.calibrated.accepts
  obtain ⟨Ω,a,⟨b⟩⟩ := lookingGlass lic (f := .id _) (e.pre (border x U F m))
  have := dispatch_additive (j) Ω
  refine ⟨Ω,a,⟨photoOf vis.1 (b.ofIso ?_)⟩⟩
  exact Graph.Rep.isoPost vis.2.some (Ω.h ⋙ lakeLine U (v) t)

end

/-! ## Single receipts -/

namespace Needle

variable {h : x.Age U p s d F m} {P R : x.Daywheel p s m A}
variable {ν : Stamp (x.machine m)}
local notation "D" => A.degrees s
variable {u : Set (A → ℚ)}
variable {c : x.raw U F m}

variable (n : Needle h P)

omit [Db.Law] [RoofLaw] [BUP.Law] [PricingAPI] [U.CI] in
lemma sharpSolo {z : SubLine (D) u}
    (a : soloLive (n.staff u) ν c z) :
    sharp ν P.ruler.reel (toll P.ruler) c ((SubLine.inc _ _).obj z) := by
  refine ⟨?_,a.2⟩
  unfold legal toll
  rw [zero_add,P.tag]
  exact a.1

def soloAt {L : Line ℚ (D) ⥤ (vista (H).st.U (v)).Obj} (k : L.Additive)
    (t : Still ν P.ruler.reel (toll P.ruler) c L) :
    SoloAt (n.staff u) ν c (SubLine.inc _ _ ⋙ L) where
  add := by infer_instance
  face _ a := t.face _ (n.sharpSolo a)
  edge z z' a b i := t.edge ((SubLine.inc _ _).map (SubLine.edge z z' i))
    (n.sharpSolo a) (n.sharpSolo b)

lemma single (vis : Visible x U F m) (mark : x.AtMark U m F 1 ν) :
    ∃ Ω : Glass x U F m (D), Splendid (A.route F) Ω ∧
      ∀ u, Nonempty (Single (n.staff u) ν (day (j) Ω u)) := by
  obtain ⟨Ω,a,⟨t⟩⟩ := fullLooking h vis mark n.solo.licensed
  exact ⟨Ω,a,fun _ => ⟨
    ⟨fun c => n.soloAt (dispatch_add _ _ _) (t.atSeed c),
      fun f _ b d => t.stitch f _ (n.sharpSolo b) (n.sharpSolo d)⟩⟩⟩

/-- Even without all seeds, retain the single-seed receipt. The stamp
only has to lag behind that seed and the dial. -/
lemma returns : Returns («H» := H) (n.staff _) n.dial.foot := by
  intro ν c normal hc hp
  let G : Graph := ⟨Unit, fun _ _ => Empty⟩
  let f : G.Map (H).grove.graph := ⟨fun _ => index c, fun e => nomatch e⟩
  have placed : (Abacus.mk ν P.ruler).Placed (B) 1 (f.comp (border x U F m)) := by
    refine ⟨one_pos, ⟨⟨normal.allowed,normal.mark,normal.spare,
      normal.factor.isBoundedUnder_le⟩,normal.factor⟩,
      fun z => hp.mono (n.live.footprint z.level),fun _ => ?_⟩
    change (H).st.Before (Batch.word c.grain.w c.grain.aux).use _
    rwa [Batch.use_word]
  obtain ⟨Ω,_,⟨r⟩⟩ := lookingGlass n.solo.licensed placed
  let Z := Ω.h.obj ((gallery x U F m).obj (index c))
  refine ⟨_,⟨n.soloAt (lakeLine_add U (v) _ Z) ?_⟩,lakeLine_long U (v) _ Z⟩
  exact stillOf ⟨(r.vertex ()).iso, (r.vertex ()).naturality⟩

/-! ## Double receipts -/

variable (o : Needle h R)
local notation "RR" => Twin.joint P R

section
omit [Db.Law] [RoofLaw] [BUP.Law] [PricingAPI] [U.CI]

lemma sharpPair {z : SubLine (D) u} {y : Pole (D)}
    (a : pairLive (n.staff u) (o.staff _) ν c z y) :
    sharp ν (RR).reel (toll (RR)) c (cross _ _ z y) := by
  refine ⟨?_,a.2⟩
  unfold legal toll
  rw [zero_add,Twin.tag]
  exact a.1

lemma arrowL (k : Twin.Cert U F P R) (z z' : SubLine (D) u) (i) (y : Pole (D)) :
    ∀ᶠ l in U.f,
      flood (v) ((RR).reel.map ((sideL (D) u y).map (SubLine.edge z z' i))) l =
      ((n.staff u).line z z' i).wr ((o.staff _).tile y) l :=
  (flood_same (v) (k.couple.lineL i.edge y.level)).mono fun _ e =>
    e.trans (flood_wr ..)

lemma arrowR (k : Twin.Cert U F P R) (z : SubLine (D) u) (y y' : Pole (D)) (i) :
    ∀ᶠ l in U.f,
      flood (v) ((RR).reel.map ((sideR (D) u z).map (SubLine.edge y y' i))) l =
      ((o.staff _).line y y' i).wl ((n.staff u).tile z) l :=
  (flood_same (v) (k.couple.lineR i.edge z.level)).mono fun _ e =>
    e.trans (flood_wl ..)

end

def twice (k : Twin.Cert U F P R)
    {L : Raw (H) (v) ⥤ Line ℚ (Zipper.both (D)) ⥤ (vista (H).st.U (v)).Obj}
    (a : ∀ c, (L.obj c).Additive) (t : Photo ν (RR).reel (toll (RR)) L) :
    Double (n.staff u) (o.staff _) ν (Split (D) u L) where
  row c := pane_additive (D) u _ (a c)
  add c z := pane_add (D) u _ (a c) z
  face c z y b := (t.atSeed c).face (cross (D) u z y) (sharpPair n o b)
  stitch f z y b e := t.stitch f (cross (D) u z y) (sharpPair n o b) (sharpPair n o e)
  hori c z z' i y b e :=
    ((t.atSeed c).edge ((sideL (D) u y).map (SubLine.edge z z' i))
      (sharpPair n o b) (sharpPair n o e)).agree <|
        (arrowL n o k z z' i y).mono fun _ g => congrArg (Mat.wl _) g
  vert c z y y' i b e :=
    ((t.atSeed c).edge ((sideR (D) u z).map (SubLine.edge y y' i))
      (sharpPair n o b) (sharpPair n o e)).agree <|
        (arrowR n o k z y y' i).mono fun _ g => congrArg (Mat.wl _) g

/-- Joint receipt, enabling comparison by the second-axis sweep
via the thermal lemma. No need to identify light with canonical
fed ruler light beyond its high prices and its prints. -/
lemma double (k : Twin.Cert U F P R)
    (vis : Visible x U F m) (mark : x.AtMark U m F 1 ν) :
    ∃ Ω : Glass x U F m (Zipper.both (D)),
      Splendid (fun w => A.route F (Zipper.fold A ℂ w)) Ω ∧
      ∀ u, Nonempty (Double (n.staff u) (o.staff _) ν (eve (j) Ω u)) := by
  obtain ⟨Ω,a,⟨t⟩⟩ := fullLooking h vis mark k.both
  refine ⟨Ω,a,fun u => ?_⟩
  rw [← split_dispatch]
  exact ⟨twice n o k (dispatch_add (j) Ω) t⟩

end Needle

/-! ## Winter: assembly -/

variable {ζ : A → ℂ} {z : F → ℂ}
local notation "D" => A.degrees s

omit [RoofLaw] in
private lemma grows {Ω : Glass x U F m (D)} {J : Glass x U F m (Zipper.both (D))}
    (l : Splendid (A.route F) Ω)
    (r : Splendid (fun w => A.route F (Zipper.fold A ℂ w)) J)
    (hw : ζ ∈ upper) (red : (V).P.Redeems (A.route F ζ) z)
    (reg : ((V).P.price z).Regular) :
    Spring ((V).P.price z) ζ Ω J where
  upper := hw
  regular := reg
  display := l hw red
  dual α β a b k :=
    r (fun | .inl i => a i | .inr i => b i) (by beta_reduce; rwa [Zipper.fold_elim,k])

variable [RangeLaw.{0}] [SubLine.PatchAPI.{0}] [RegionAPI]
variable [StrictifyLaw] [SubLine.TipAPI.{0}]
variable [Console.RaceLaw] [Filler.Law] [GenerationAPI] [ZoomKit] [Console.BudgetLaw]
variable [Thermal] [BroadAPI.{0}]
variable [DayLaw] [SealLaw] [Twin.Law]

private lemma harvest (h : x.Age U p s d F m) (vis : Visible x U F m)
    (sub : A ⊆ F) (slots : A.slots = F.slots)
    (hw : ζ ∈ upper) (red : (V).P.Redeems (A.route F ζ) z) :
    Climate (j) A ((V).P.price z) (cost s ζ) := by
  obtain ⟨P,R,k⟩ := Twin.Law.pair h A sub slots
  let n := Needle.first h k
  let o := Needle.second h k
  let ν := frank (x.machine m) (H).st (m.mark F)
  have f : ν.Final (H).st := final_frank (h.scenery.final h.decks)
  have g := f.1
  have mark : x.AtMark U m F 1 ν :=
    ⟨rfl,one_pos,⟨g.allowed,g.mark,g.spare,g.factor.isBoundedUnder_le⟩,g.factor⟩
  obtain ⟨Ω,l,a⟩ := n.single vis mark
  obtain ⟨J,r,b⟩ := n.double o k vis mark
  have post : Beacon (j) Ω J ν n.dial o.dial :=
    ⟨k.couple.disjoint,a,b,o.returns⟩
  have lights := (h.lights .direct).ready
  exact Beacon.showsClimate (j) Ω J post h.nonempty sub slots f (even _ _ _)
    ⟨h.aboard,h.lamp⟩ x.scenery.regionTest h.scenery.regionTest h.scenery.region_disjoint
    (grows l r hw red ((lights.display .direct red.mem).regular (lights red.mem).regular))
    ((lights.complete .direct red.mem).direct (by trivial))
    (eve_long (j) J) _ (fun _ _ => rfl)

end year

open Probe
variable [Db.Law] [RoofLaw] [BUP.Law] [PricingAPI]

variable [RangeLaw.{0}] [SubLine.PatchAPI.{0}] [RegionAPI]
variable [StrictifyLaw] [SubLine.TipAPI.{0}]
variable [Console.RaceLaw] [Filler.Law] [GenerationAPI] [ZoomKit] [Console.BudgetLaw]
variable [Thermal] [BroadAPI.{0}]
variable [DayLaw] [SealLaw] [Twin.Law]

public theorem winterImpl : Winter where
  snow {I K _ T _ x U _ _ _ _ _} h hinged raw _ sub slots _ _ hw red := by
    have : U.CI := ⟨_,h.decks.growing⟩
    exact harvest h ⟨hinged,raw⟩ sub slots hw red

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow
