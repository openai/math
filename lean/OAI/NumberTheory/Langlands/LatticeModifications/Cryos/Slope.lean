module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fall
public import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Squall
public import OAI.NumberTheory.Langlands.AbbeyChoir
import OAI.NumberTheory.Langlands.PassCurtain
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Pilot
import OAI.NumberTheory.Langlands.BUP.Tempo
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.BookUtil

/-!
# Pull both speeds

A recipe for descending qualifying charges. For the family
at faster speed, calibration is required for every bare mount
and tube price; a match of horizontal actions and of prices
therefore suffices. For the current charge, we need to know
that representatives in the acceleration square match as well.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cryos

open DG Emission Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Pair Illum _root_.CategoryTheory
set_option autoImplicit false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
    {f : Starlight} {c : Seal.Mode} {A : f.S.Request}
    {F G H J : Face} {i j k : (f.S.theme I).Pad U}
    {m n o : f.records I}

def Slalom (f : Starlight) (U : UFrame I) (c : Seal.Mode)
    (F G : Face) (m n : f.records I)
    (e : (f.bare U F m c).venue.C ⟶ (f.bare U G n c).venue.C) : Prop :=
  f.Bright → ∀ {s : Spool f U} {x : StarFinder f U F m c} {y : StarFinder f U G n c}
    (u : Mount s x.focus) (v : Mount s y.focus),
    u.showpiece.action.DSlide v.showpiece.action e

lemma Slalom.inv {e} (h : Slalom f U c F G m n e) [iso : IsIso e] :
    Slalom f U c G F n m (inv e) :=
  fun b _ _ _ u v ↦ (h b v u).inv

lemma Slalom.comp [CoreLaw] {e e'} (h : Slalom f U c F G m n e)
    (l : Slalom f U c G H n o e') {p s} (z : (f.years I).Grown U p s G n) :
    Slalom f U c F H m o (e ≫ e') := by
  intro b spool _ _ u v
  have day := CoreLaw.day (f := f) b.inert z.choose_spec c
  obtain ⟨w⟩ := (day.movie day.find.some).mount spool
  exact (h b u w).trans (l b w v)

structure Down (f : Starlight) (c : Seal.Mode) (A : f.S.Request) (J : Face)
    (F G : Face) (i j : (f.S.theme I).Pad U)
    (e : (f.bare U F i.data c).venue.C ⟶ (f.bare U G j.data c).venue.C) : Prop where
  ring : ∃ p s, Loop.Ringing U f.y p s A F J
  fits : Loop.Fits A F J i
  fall : Fall (f.bare U F i.data c).venue (f.bare U G j.data c).venue e
  slalom : Slalom f U c F G i.data j.data e
  slab : Slab U (fun _ ↦ (f.bare U F i.data c).venue) (fun _ ↦ (f.bare U G j.data c).venue)
    e (f.accel c A F J i) (f.accel c A G J j) (fun _ ↦ e)

open _root_.Filter in
omit [Serre.Available] [Db.Law] in
lemma seen [Price.InitialAPI] [BookLaw] {ι κ : Type} {L : Lab ι} {M : Lab κ}
    {X : I → L.Venue} {Y : I → M.Venue} {e : ∀ a, (X a).C ⟶ (Y a).C}
    (h : Catalog.Cheap U X Y e) :
    (Catalog.family U X).bup.Admits (Catalog.family U Y).bup id e := by
  -- Retain also this fact from Cheap.via.
  obtain ⟨_, a⟩ := h.src
  obtain ⟨_, b⟩ := h.tgt
  obtain ⟨_, ha⟩ := h.bound
  exact (a.inPrint.family_matches L.base_mem).admits
    (b.inPrint.family_matches M.base_mem) tendsto_id (DSeries.moves_of_toll ha)

omit [Db.Law] in
/-- Representatives of acceleration pass across a Slab square. -/
lemma downstream [Price.InitialAPI] [BookLaw]
    {e : (f.bare U F i.data c).venue.C ⟶ (f.bare U G j.data c).venue.C}
    (s : Slab U (fun _ ↦ (f.bare U F i.data c).venue) (fun _ ↦ (f.bare U G j.data c).venue)
      e (f.accel c A F J i) (f.accel c A G J j) (fun _ ↦ e))
    (y : (f.bare U F i.data c).C)
    (x : (f.bare U F i.data c).future.pre.Obj)
    (a : Nonempty ((f.accel c A F J i).obj y ≅ (f.bare U F i.data c).future.ob x)) :
    ∃ p, Nonempty ((f.accel c A G J j).obj (e.obj y) ≅
      (f.bare U G j.data c).future.ob ⟨fun n ↦ e.obj (x.val n), p⟩) := by
  let x' : (f.bare U G j.data c).future.pre.Obj := ⟨_, (seen s.cheap).bulk _ x.2⟩
  refine ⟨x'.property, ⟨?_⟩⟩
  refine (e.objComp (f.accel c A G J j) y).symm ≪≫ ?_
  rw [s.eq]
  exact DMap.objComp .. ≪≫ (DMap.h _).mapIso a.some ≪≫
    (s.cheap.via.obj x x' (fun _ ↦ ⟨Iso.refl _⟩)).some

namespace Down

variable [Price.InitialAPI] [BookLaw] {e} (d : Down f c A J F G i j e)
include d

lemma comp [CoreLaw] {e'} (d' : Down f c A J G H j k e') :
    Down f c A J F H i k (e ≫ e') :=
  have ⟨_, _, r⟩ := d'.ring
  ⟨d.ring, d.fits, d.fall.comp d'.fall,
    d.slalom.comp d'.slalom (r.once.grown d'.fits), d.slab.comp d'.slab⟩

variable {χ : (f.bare U G j.data c).C → ℂ} {h : I → (f.bare U G j.data c).C → ℂ}

lemma beckons (b : Beckons (f.accel c A G J j) h χ) :
    Beckons (f.accel c A F J i) (fun k ↦ h k ∘ e.obj) (χ ∘ e.obj) := by
  intro y x a
  obtain ⟨p, h⟩ := downstream d.slab y x a
  exact b (e.obj y) _ h

variable [DayLaw] [CoreLaw]
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
    {a : TFun N f.H}

lemma bora (cur : ∀ [AllLengths N], Law.JoinPrinciple N → CurtainLaw N)
    (b : Bora f c A G J j a χ h) :
    Bora f c A F J i a (χ ∘ e.obj) (fun k ↦ h k ∘ e.obj) where
  bright := b.bright
  lengths := b.lengths
  greeting := b.greeting
  ring := d.ring
  fits := d.fits
  beckons := d.beckons b.beckons
  admits := by
    intro x s u z hz k
    obtain ⟨_, _, r⟩ := d.ring
    have age := (r.once.grown d.fits).choose_spec
    have day := CoreLaw.day (f := f) b.bright.inert age c
    obtain ⟨_, _, r'⟩ := b.ring
    have day' := CoreLaw.day (f := f) b.bright.inert (r'.once.grown b.fits).choose_spec c
    obtain ⟨y⟩ := day'.find
    obtain ⟨v⟩ := (day'.movie y).mount s
    obtain ⟨w, hw, shows⟩ := d.fall.shows hz

    let g := a.seq (U.rankedDiagT f.H)
    have := b.lengths
    have := cur b.greeting.join
    have draw : (f.bare U F i.data c).venue.DrawCurtain (f.bare U G j.data c).venue
        (u.showpiece.restrict g) (v.showpiece.restrict g) e := by
      refine CurtainLaw.draws (age.lights c).staffed ?_
        ((d.slalom b.bright u v).on_rep.restrict g) hz hw shows
      obtain ⟨reg, lit⟩ := (day.movie x).lively b.greeting u.toCamera
      exact ⟨reg, fun ht ↦ lit _ ht, fun l {_} ht ↦ u.scale b.greeting ht l⟩
    exact draw _ (fun _ ht ↦ b.admits y v ht k) z hz

lemma squall (cur : ∀ [AllLengths N], Law.JoinPrinciple N → CurtainLaw N)
    {n} (g : Squall f c A G J j a χ h n) :
    Squall f c A F J i a (χ ∘ e.obj) (fun k ↦ h k ∘ e.obj) n := by
  obtain ⟨b, pay⟩ := g
  refine ⟨d.bora cur b, fun K kc k ↦ ?_⟩
  obtain ⟨S, sc, s, a⟩ := d.fall K kc k
  obtain ⟨r, rp, bud⟩ := pay S sc s
  refine ⟨_, rp, fun z hz t ht ↦ ?_⟩
  obtain ⟨w, hw, m⟩ := a z hz
  specialize bud w hw t ht
  specialize m t (one_pos.trans_le ht)
  constructor
  · intro X
    simpa only [m.mass, one_mul] using! bud.cap (e.obj X)
  · intro i X
    simpa only [m.mass, one_mul] using! bud.hi i (e.obj X)

end Down

lemma Bora.counts [TimeLaw] [Law.Calc] {χ}
    (b : Bora f c A F J i (.id _) χ (fun _ ↦ χ)) :
    Counts f U F i.data c χ := by
  intro x e k a u lens z hz _ _ _ _ _ _ fits
  have := b.lengths
  have h : χ ∈ (f.bare U F i.data c).venue.curtain k.hostId :=
    fun _ hv ↦ b.admits x k hv U.nonempty.some
  exact ⟨Venue.cap_curtain hz h, fun hl bound ↦
    (b.frost (TFun.hc_abbey_unit _) x hz hl ⟨bound, fun _ ↦ bound⟩).quotes k u lens fits⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cryos
