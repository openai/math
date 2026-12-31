module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stencil
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Swap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Zipper
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Harmony
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-!
# The array step

`Cable`: a morphism of tape data sufficient to pull back fixedness
through width, and also horizontal backing (using stencils).

`Socket`: packages two home transports of recitals plus a swap between
their tapes. We show how to bring across a whole recital as a `guest`.
For this we need a compatibility with positive-arity repeats on the right,
so the slot theorem for unary glyphs can be used for arbitrary array arities.
Only weak existence of column-wise compatibility is required; see
`Repeat`, `Wired`. No general functoriality on tape morphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Terrain}
  {T U : ETape P L}

structure Cable (T U : ETape P L) where
  slot (X w) : Mor (T.S X w).obj (U.S X w).obj
  tape (w) : Mor (T.T w).obj (U.T w).obj
  ev (X w) : slot X w ≫ₐ U.ev X w = T.ev X w ≫ₐ tape w
  rad (p X u w) : slot X w ≫ₐ U.radS p X u w = T.radS p X u w ≫ₐ slot X u

namespace Cable

theorem full_clear {A : R.Bundle} (ha : A.Neutral) : A.Clear ⊤ := by
  rw [Bundle.Clear, A.d_top, ha.deg]
  simp

theorem clear_pull {A B : R.Bundle} (ha : A.Neutral) (hb : B.Neutral) (f : Mor A.obj B.obj)
    {y : B.Cut} (hy : B.Clear y) : A.Clear ((A.map B f).pull y) := by
  apply Covers.is_clear _ ha
  simpa only [add_zero] using (Covers.clear (full_clear ha)).pull (Covers.clear hy)
    ⟨f,rfl⟩ (Capped.neutral hb)

variable (c : Cable T U)

abbrev line (X w) := (T.S X w).map (U.S X w) (c.slot X w)
abbrev base (w) := (T.T w).map (U.T w) (c.tape w)

lemma ev_line (X w) :
    c.line X w ≫ₐ U.evG X w = T.evG X w ≫ₐ c.base w := by
  unfold line base ETape.evG
  rw [Bundle.map_seq_map,Bundle.map_seq_map,c.ev]

lemma rad_line (p X u w) :
    c.line X w ≫ₐ U.radSG p X u w = T.radSG p X u w ≫ₐ c.line X u := by
  unfold line ETape.radSG
  rw [Bundle.map_seq_map,Bundle.map_seq_map,c.rad]

lemma fixed {X u} {y : (U.S X u).Cut} (h : Slot.Fixed U X u y) :
    Slot.Fixed T X u ((c.line X u).pull y) := by
  intro p q w uw
  rw [← Mor.seq_pull, ← Mor.seq_pull, ← c.rad_line, ← c.rad_line,
    Mor.seq_pull, Mor.seq_pull, h p q uw]

theorem stencil [Full R] [ETape.RankAPI] (H : Fit T) (G : Fit U)
    {x : Glyph t T} {y : Glyph t U}
    (sx : x.Stable .full) (sy : y.Stable .full) (st : y.Stencil)
    (e : ∀ X : t.Frame L, x X 0 = (c.line X 0).pull (y X 0)) : x.Stencil := by
  have all (X : t.Frame L) (w) : x X w = (c.line X w).pull (y X w) := by
    let q : Nat.Primes := ⟨2,Nat.prime_two⟩
    exact (sx.flow H q X).equal
      ((sy.flow G q X).back (k := H.flow q X) (g := c.line X) (fun _ => c.rad_line ..))
      ⟨0,e X⟩ w
  intro X w hw
  have hw₀ : 0 ≤ w := hw ▸ X.val.mass_pos.le
  have eq : x.print X w = (c.base w).pull (y.print X w) := by
    apply (H.ev_mass X hw).epic.pull_injective
    unfold Glyph.print
    rw [(H.ev_mass X hw).monic.pull_push,← Mor.seq_pull, ← ev_line,
      Mor.seq_pull,(G.ev_mass X hw).monic.pull_push]
    exact all ..
  rw [eq]
  obtain ⟨cl,p⟩ := st X w hw
  refine ⟨clear_pull (H.neutral hw₀) (G.neutral hw₀) _ cl, fun Y => ?_⟩
  rw [Glyph.print, Mor.push_le_iff, ← Mor.seq_pull, ← ev_line, Mor.seq_pull, all]
  exact Mor.pull_mono _ (Mor.push_le_iff.mp (p Y))

end Cable

variable {K : R.Bundle}

def sleeve (z : K.Cut) (B : R.Bundle) : (K.tensor B).Cut :=
  (tRight B.gen).sub z

def sleeveGlyph (z : K.Cut) (t : Terrain) (U : ETape P L) :
    Glyph t (U.amplify K) :=
  fun X w => sleeve z (U.S X w)

lemma sleeve_clear {B : R.Bundle} (hn : B.Neutral) {z : K.Cut} (hc : K.Clear z) :
    (K.tensor B).Clear (sleeve z B) := by
  unfold Bundle.Clear at *
  have hr : K.Rational z := Bundle.d_ne_bot.mp (by rw [hc]; exact WithBot.coe_ne_bot)
  rw [sleeve, ← Sb.tensor_top, Bundle.d_tensor hr B.rational_top, hc, B.d_top, hn.deg]
  simp

lemma sleeve_push_le (z : K.Cut) (A B : R.Bundle) (f : Mor A.obj B.obj) :
    ((K.tensor A).map (K.tensor B) (aid _ ⊗ₐ f)).push (sleeve z A) ≤ sleeve z B := by
  unfold sleeve
  rw [Bundle.map_tensor, Bundle.map_aid, ← Sb.tensor_top, ← Sb.tensor_top,
    Sb.push_tensor, Mor.aid_push]
  exact Sb.tensor_mono le_rfl le_top

lemma sleeve_push (z : K.Cut) (A B : R.Bundle) (f : Mor A.obj B.obj)
    (hf : (A.map B f).Epic) :
    ((K.tensor A).map (K.tensor B) (aid _ ⊗ₐ f)).push (sleeve z A) = sleeve z B := by
  unfold sleeve
  rw [Bundle.map_tensor, Bundle.map_aid, ← Sb.tensor_top, ← Sb.tensor_top,
    Sb.push_tensor, Mor.aid_push]
  have h := hf.push_pull ⊤
  rw [Mor.pull_top] at h
  rw [h]

lemma sleeve_stable (H : Fit U) (z : K.Cut) :
    (sleeveGlyph z t U).Stable .full :=
  fun _ {_ _ _} _ _ h => sleeve_push _ _ _ _ (H.radG_iso _ _ h).epic

lemma sleeve_all (H : Fit U) (G : Fit (U.amplify K)) {x : Glyph t (U.amplify K)}
    (sx : x.Stable .full) (z : K.Cut) (X : t.Frame L)
    (e : x X 0 = sleeve z (U.S X 0)) (w) : x X w = sleeve z (U.S X w) :=
  (sx.flow G ⟨2,Nat.prime_two⟩ X).equal ((sleeve_stable H z).flow G _ X) ⟨0,e⟩ w

lemma sleeve_stencil [Full R] [ETape.RankAPI] (H : Fit U)
    {z : K.Cut} (hc : K.Clear z) : (sleeveGlyph z t U).Stencil := by
  intro X w hw
  have e : (sleeveGlyph z t U).print X w = sleeve z (U.T w) :=
    sleeve_push _ _ _ _ (H.ev_mass X hw).epic
  rw [e]
  exact ⟨sleeve_clear (H.neutral (hw ▸ X.val.mass_pos.le)) hc, fun _ => sleeve_push_le ..⟩

namespace Cable

/-! ### A matrix of coefficient changes -/

variable {a : Mat}

def wire {C : Ac} (F : AF Mat C) {X : C} (g : Idx a → Mor (F Mat.one) X) :
    Mor (F a) X :=
  ∑ i, F.map (Mat.pr i) ≫ₐ g i

lemma wire_iota {C : Ac} (F : AF Mat C) {X : C} (g : Idx a → Mor (F Mat.one) X)
    (i) : F.map (Mat.iota i) ≫ₐ wire F g = g i := by
  rw [wire,Mor.seq_sum,Finset.sum_eq_single i]
  · rw [← Mor.seq_assoc, ← AF.map_seq, Mat.iota_pr, ite_eq_left rfl, AF.map_aid, Mor.aid_seq]
  · intro j _ n
    rw [← Mor.seq_assoc, ← AF.map_seq, Mat.iota_pr, ite_eq_right (Ne.symm n)]
    simp
  · simp

lemma cross_col (A B : R.Bundle) (f : Mor A.obj B.obj) (r : Mor Mat.one a) :
    A.objArrayMat r ≫ₐ A.objArrayHom B f a = f ≫ₐ B.objArrayMat r := by
  rw [Bundle.objArrayHom_nat, Bundle.objArrayHom_one]
  rfl

lemma ext_col (A : R.Bundle) {B} {f g : Mor (A.array a).obj B}
    (e : ∀ i, A.objArrayMat (Mat.iota i) ≫ₐ f = A.objArrayMat (Mat.iota i) ≫ₐ g) :
    f = g :=
  Mat.ext_iota A.objArrays e

variable (K) (K' : R.Bundle) (g : Idx a → Mor K.obj K'.obj)

def splice (A : R.Bundle) :
    Mor ((K.tensor A).array a).obj (K'.tensor A).obj :=
  wire (K.tensor A).objArrays (fun i => g i ⊗ₐ aid _)

lemma iota_splice (A : R.Bundle) (i) :
    (K.tensor A).objArrayMat (Mat.iota i) ≫ₐ splice K K' g A = g i ⊗ₐ aid _ :=
  wire_iota (K.tensor A).objArrays (fun i => g i ⊗ₐ aid _) i

lemma splice_nat (A B : R.Bundle) (f : Mor A.obj B.obj) :
    splice K K' g A ≫ₐ aid _ ⊗ₐ f =
      (K.tensor A).objArrayHom (K.tensor B) (aid _ ⊗ₐ f) a ≫ₐ splice K K' g B := by
  apply ext_col
  intro i
  rw [← Mor.seq_assoc, iota_splice, ← Mor.seq_assoc, cross_col]
  erw [Mor.seq_assoc, iota_splice,
    ← tMap_seq, ← tMap_seq, Mor.seq_aid, Mor.seq_aid, Mor.aid_seq, Mor.aid_seq]

def loom (T : ETape P L) : Cable ((T.amplify K).array a) (T.amplify K') where
  slot X w := splice K K' g (T.S X w)
  tape w := splice K K' g (T.T w)
  ev _ _ := splice_nat K K' g _ _ _
  rad _ _ _ _ := splice_nat K K' g _ _ _

end Cable
end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Slot-law sockets for recital fusion
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Mixup
open ArithmeticIntersections Packet Arith Slot
open scoped Ac

variable {L : ℝ} {f : Fixture L} {v : Venue f} {t : Terrain} {D E : Desk t}
  {b : Broadcast v D} {c : Broadcast v E}

structure Setup (v : Venue f) (t : Terrain) where
  m : Map v.B.R v.B.R
  places (p) : m.place (v.B.P.place p) = v.B.P.place p
  strong : m.Strong
  wide : t.L ≤ L

variable {s : Setup v t}

abbrev Setup.bare (s : Setup v t) (b : Broadcast v D) := b.T.map s.m v.B.P

lemma Setup.fit (s : Setup v t) (b : Broadcast v D) : (s.bare b).Valid :=
  Flow.valid_move s.places s.strong b.valid

structure Bed (s : Setup v t) (b : Broadcast v D) where
  K : v.B.R.Bundle
  neutral : K.Neutral
  rank : K.rank = 1
  lane : HomeLane s.m K b.showAt

namespace Bed
variable (d : Bed s b)

abbrev T := plus v.B.P s.m d.K b.T

lemma unit : d.T.mult = 1 :=
  show d.K.rank * b.T.mult = 1 by rw [d.rank,b.unit,mul_one]

lemma fits [FitKit] : Fits d.T :=
  FitKit.array _ _ d.lane.valid

end Bed

structure Socket (s : Setup v t) (b : Broadcast v D) (c : Broadcast v E) where
  l : Bed s b
  r : Bed s c
  sw : Swap v.B.P s.m t r.K l.K b.T c.T
  laws : sw.Laws
  flip : sw.symm.Laws

namespace Socket
variable (p : Socket s b c)

def inv : Socket s c b :=
  ⟨p.r,p.l,p.sw.symm,p.flip,p.laws⟩

def zip : Zipper t p.l.T p.r.T :=
  ⟨p.sw,p.laws.res,p.laws.cross⟩

structure Repeat (a : Mat) where
  K : v.B.R.Bundle
  neutral : K.Neutral
  rank : K.rank = (c.T.array a).mult
  lane : HomeLane s.m K b.showAt
  sw : Swap v.B.P s.m t p.r.K K b.T (c.T.array a)
  laws : sw.Laws
  g : Idx a → Mor p.l.K.obj K.obj
  append (X : t.Frame L) (i) :
    (p.sw X).hom ≫ₐ p.r.K.obj ◁ₐ s.m.c.map ((c.T.S X 0).objArrayMat (Mat.iota i)) =
      g i ▷ₐ (s.bare b |>.S X 0).obj ≫ₐ (sw X).hom

def Wired : Prop :=
  ∀ a, Nonempty (Idx a) → Nonempty (p.Repeat a)

variable {p}

namespace Repeat

variable {a : Mat} (r : p.Repeat a)

abbrev T := plus v.B.P s.m r.K b.T

def cable : Cable (p.l.T.array a) r.T :=
  Cable.loom p.l.K r.K r.g (s.bare b)

/-- Natural comparison of the swapped tapes, at any positive arity.
Key step allowing us to use slot fusion's unary-only laws. -/
lemma square (X : t.Frame L) :
    r.cable.slot X 0 ≫ₐ (r.sw X).hom ≫ₐ (p.r.lane.bridge X 0 a).hom =
      ((p.zip.grid a).slot X).hom := by
  change Cable.splice p.l.K r.K r.g _ ≫ₐ _ =
    (p.l.T.S X 0).objArrayHom (p.r.T.S X 0) (p.sw X).hom a
  apply Cable.ext_col
  intro i
  erw [Cable.cross_col, ← Mor.seq_assoc]
  erw [Cable.iota_splice, ← Mor.seq_assoc, ← r.append, Mor.seq_assoc, p.r.lane.col]
  rfl

abbrev door (_ : p.Repeat a) (X : t.Frame L) :=
  ((plus v.B.P s.m p.r.K (c.T.array a)).S X 0).mapIso
    ((p.r.T.array a).S X 0) (p.r.lane.bridge X 0 a)

lemma squares (X : t.Frame L) :
    r.cable.line X 0 ≫ₐ r.sw.generic X ≫ₐ (r.door X).hom =
      (p.zip.grid a).g X := by
  change r.cable.line _ _ ≫ₐ r.sw.generic _ ≫ₐ Bundle.map _ _ _ = _
  unfold Cable.line Swap.generic Zipper.g
  erw [Bundle.map_seq_map, Bundle.map_seq_map, r.square]

private lemma cutLast {C : Ac} {X Y Z : C} (m : Mor X Y) (e : IsoA Y Z) (i : IsoA X Z)
    (h : m ≫ₐ e.hom = i.hom) : m.IsIso := by
  have p : i.hom ≫ₐ e.inv = m := by rw [← h, Mor.seq_assoc,e.hom_inv,Mor.seq_aid]
  rw [← p]
  exact (i.trans e.symm).hom_isIso

lemma iso (X : t.Frame L) : (r.cable.line X 0).IsIso :=
  cutLast _
    (((r.T.S X 0).mapIso _ (r.sw X)).trans (r.door X))
    (((p.l.T.array a).S X 0).mapIso _ ((p.zip.grid a).slot X))
    (r.squares X)

lemma transfer (y : E.F.pred a) (X) :
    ((p.zip.grid a).g X).pull (p.r.lane.over.glyph y X 0) =
      (r.cable.line X 0).pull (r.sw.foreign X (c.showAt.glyph y X 0)) := by
  rw [← r.squares, Mor.seq_pull, Mor.seq_pull, p.r.lane.glyph]
  erw [(r.door X).hom_monic.pull_push]
  rfl

end Repeat

variable [FitKit]

include p in
lemma empty {a} (h : ¬ Nonempty (Idx a)) : VoidTape (p.l.T.array a) := by
  have := not_nonempty_iff.mp h
  rcases (p.l.fits a).cases with v | v
  · have m := v.mult_pos
    simp only [ETape.array_mult, Fintype.card_eq_zero, Nat.cast_zero, zero_mul,
      lt_self_iff_false] at m
  · exact v

variable (p)

/-- Recital transported from the right bed. -/
def guest : Recital E p.l.T := p.zip.carryBack p.l.fits p.r.lane.over

lemma widens : c.showAt.Widens p.guest :=
  Recital.Widens.trans p.r.lane.widens
    (p.zip.widens p.l.fits p.r.lane.over (p.l.unit.trans p.r.unit.symm))

lemma rank {a} (y : E.F.pred a) (X w) :
    rk (p.guest.glyph y X w) = rk y * X.val.mass := by
  rw [guest, Zipper.glyph_back, Zipper.rank, p.r.lane.laws.rank]
  erw [p.r.unit,one_mul]

lemma point (y : E.F.Single) (X) :
    p.guest.glyph y X 0 = p.sw.foreign X (c.showAt.glyph y X 0) := by
  rw [guest, Zipper.glyph_one, p.r.lane.single]
  rfl

lemma far (q) (y : (E.wheel q).Single) (X l h) :
    p.guest.joint q y X 0 l h = p.sw.far X q l h (c.showAt.joint q y X 0 l h) := by
  rw [guest, Zipper.joint_one,p.r.lane.joint]
  rfl

variable {p} (w : p.Wired)
include w

lemma Wired.fixed {a} (y : E.F.pred a) (X : t.Frame L) :
    Fixed (p.l.T.array a) X 0
      (((p.zip.grid a).g X).pull (p.r.lane.over.glyph y X 0)) := by
  by_cases h : Nonempty (Idx a)
  · obtain ⟨r⟩ := w a h
    rw [r.transfer y]
    exact r.cable.fixed (r.laws.fixed _ (c.laws.warm.pure y) X)
  intro _ _ u _
  exact ((empty (p := p) h).slotG X u).onlyCut

lemma Wired.pure {a} (y : E.F.pred a) : (p.guest.glyph y).Pure .full :=
  (p.zip.grid a).pure (p.l.fits a) (p.r.lane.laws.warm.pure y) (w.fixed y)

lemma Wired.back [ETape.RankAPI] {a} (y : E.H.pred a) :
    (p.guest.glyph (E.hf y)).Backed .full := by
  have hst := (w.pure (E.hf y)).stable
  refine Glyph.Stencil.backed (p.l.fits a) ?_ s.wide hst (p.rank _)
  by_cases h : Nonempty (Idx a)
  · obtain ⟨r⟩ := w a h
    obtain ⟨z,cl,e⟩ := r.laws.backed _
      (c.laws.warm.pure (E.hf y)) (c.laws.warm.backed y)
    have fit := (s.fit b).fit
    refine r.cable.stencil (p.l.fits a) r.lane.valid.fit hst
      (sleeve_stable fit z) (sleeve_stencil fit cl) ?_
    intro X
    rw [guest, Zipper.glyph_zero, r.transfer]
    exact congrArg _ (e X)
  intro X u _
  have q := (empty (p := p) h).tapeG u
  refine ⟨?_,fun _ => q.onlyCut.le⟩
  rw [show (p.guest.glyph (E.hf y)).print X u = ⊥ from q.onlyCut]
  exact Bundle.d_bot _

lemma Wired.laws [ETape.RankAPI] (sp : E.Spokes) : p.guest.Laws :=
  p.zip.laws p.l.fits sp p.r.lane.laws (p.l.unit.trans p.r.unit.symm)
    w.fixed w.back

end Socket

lemma Bed.kept (d : Bed s b) : VoiceKept s.m b d.lane.over where
  laws := d.lane.laws
  widens := d.lane.widens
  eval p x e X l h := by
    rw [d.lane.eval s.places s.strong b.valid, d.rank, one_mul]
    exact (iso_eval e (ear_moved s.places s.strong b.valid b.showAt p x X 0 l h)).symm

namespace Socket.Wired

private def isoCut {C : Ac} [Abel C] {X Y : C} {f : Mor X Y} (hf : f.IsIso) (y : Sb Y) :
    IsoA (f.pull y).obj y.obj :=
  ((f.pull y).incl_monic.seq hf.monic).iso y.incl_monic (by
    rw [Mor.range_seq, Sb.range_incl, Sb.range_incl, hf.epic.push_pull])

variable [ETape.RankAPI] [FitKit] {p : Socket s b c}

lemma kept (w : p.Wired) (sp : E.Spokes) : VoiceKept s.m c p.guest where
  laws := w.laws sp
  widens := p.widens
  eval q y e X l h := by
    rw [← p.r.kept.eval q y e X l h]
    unfold Ear
    rw [Socket.guest, Zipper.joint_one]
    exact iso_eval e (isoCut (p.zip.ri q X l h) _)

lemma mask (w : p.Wired) (sp : E.Spokes) : Nonempty (Mask v E) := by
  refine ⟨{
    T := s.bare b
    K := p.l.K
    s := p.guest
    valid := s.fit b
    unit := b.unit
    neutral := p.l.neutral
    rank := p.l.rank
    valid_amp := p.l.lane.valid
    laws := w.laws sp
    horizontal := ?_ }⟩
  intro y
  obtain ⟨z,cl,e⟩ := p.laws.backed (c.showAt.glyph (E.hf y))
    (c.laws.warm.pure _) (c.laws.warm.backed _)
  exact ⟨z,cl,fun X =>
    sleeve_all (s.fit b).fit p.l.lane.valid.fit
      (w.pure (E.hf y)).stable z X ((p.point _ X).trans (e X))⟩

end Socket.Wired
end OAI.NumberTheory.Langlands.GaloisReciprocity.Mixup
