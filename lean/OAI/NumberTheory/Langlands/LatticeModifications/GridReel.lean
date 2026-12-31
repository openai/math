module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Paired
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Reel
import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Grade.LensMat

/-!
# Gridding vertically

Synchronization across a lens:
matching the ingredients of two atlas frames matches the associated reels.
The construction is fully yearwise so the exceptional set needn't
depend on which line or arrow is being tested.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Probe _root_.CategoryTheory Filter

variable {I σ : Type} {M : Machine I} {d : σ → ℕ}
variable {U : UFrame I}
variable {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
variable {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
variable {R : Graded B.N PIT.Grade} {R' : ∀ i, Graded (B' i).N PIT.Grade}

namespace PIT.Atlas

variable [Finite σ]

@[instance_reducible]
def reel (A : Atlas M d) : Emission.Reel M (Line ℚ d) where
  packet t := A.box (Line.level t)
  map {t u} f := A.arrow (x := Line.level t) (y := Line.level u) f

@[instance_reducible]
def Frame.reel (F : Frame R d) : Emission.Frame B R (Line ℚ d) where
  packet t := F.pkt (Line.level t)
  map {t u} f := F.arrow (x := Line.level t) (y := Line.level u) f

theorem reel_frame (A : Atlas M d) (i j) : A.reel.frame i j = (A.frame i j).reel := rfl

end PIT.Atlas

variable [Serre.Available.{0}] {L : Lens e U e'} {C : L.Grade R R'}

namespace Lens

theorem Rel.smul_grid {X Y} {X' Y'} {x : L.Cross X X'} {y : L.Cross Y Y'}
    {f f'} (h : L.Rel x y f f') (q : ℚ) : L.Rel x y (q • f) (fun i => q • f' i) := by
  let a : B.Arr X Y →+ Mor (L.clasp x).obj (L.clasp y).obj :=
    { toFun f := (L.clasp x).lift _ (e.map f)
      map_zero' := by simp
      map_add' := by intros; simp }
  let b : (∀ i, (B' i).Arr (X' i) (Y' i)) →+ Mor (L.clasp x).obj (L.clasp y).obj :=
    { toFun f := (L.clasp x).map _ (fun i => (e' i).map (f i))
      map_zero' := by simp
      map_add' := by intros; simp }
  change b f' = a f at h
  change b (q • f') = a (q • f)
  rw [map_rat_smul, map_rat_smul, h]

theorem Grade.MatRel.smul_grid {p r : L.Pkt PIT.Grade} {f f'} (h : C.MatRel p r f f') (q : ℚ) :
    C.MatRel p r (q • f) (fun i => q • f' i) :=
  fun j k => (h j k).car.arr.smul_grid q

end Lens

namespace Emission

variable {T : Type} [SmallCategory T]

@[instance_reducible]
def Frame.weave (a b : Frame B R T) : Frame B R T where
  packet t := (a.packet t).mul (b.packet t)
  map f := ((a.map f).wr _).seq ((b.map f).wl _)

theorem Match.weave {a b : Frame B R T} {a' b'}
    (ha : Match C a a') (hb : Match C b b') :
    Match C (a.weave b) (fun i => (a' i).weave (b' i)) := by
  obtain ⟨p, rfl, hp⟩ := ha
  obtain ⟨q, rfl, hq⟩ := hb
  refine ⟨{
    packet t := (p.packet t).mul (q.packet t)
    l := (p.left.weave q.left).map
    r i := ((p.right i).weave (q.right i)).map
    rel f := ((p.rel f).wr _).seq ((q.rel f).wl _)
  }, rfl, ?_⟩
  filter_upwards [hp, hq] with i hi hi'
  rw [← hi, ← hi']
  rfl

def Frame.extendLine (a : Frame B R (MonoLine ℚ d)) (x y) :
    (bundle d x ⟶ bundle d y) →ₗ[ℚ] Mat R B.A (a.packet ⟨x⟩) (a.packet ⟨y⟩) :=
  (Finsupp.linearCombination ℚ (a.map : Monom d x y → _)).comp Line.coeff.toLinearMap

@[instance_reducible]
def Frame.onLine (a : Frame B R (MonoLine ℚ d)) : Frame B R (Line ℚ d) where
  packet t := a.packet t.obj
  map {t u} f := a.extendLine (Line.level t) (Line.level u) f

theorem Match.onLine {a : Frame B R (MonoLine ℚ d)} {a'} (h : Match C a a') :
    Match C a.onLine (fun i => (a' i).onLine) := by
  obtain ⟨p, rfl, hp⟩ := h
  have H (x y) (f : bundle d x ⟶ bundle d y) :
      C.MatRel (p.packet ⟨x⟩) (p.packet ⟨y⟩)
        (p.left.extendLine x y f) (fun i => (p.right i).extendLine x y f) := by
    induction f using Line.induction with
    | zero => simp only [map_zero]; exact C.mat_zero _ _
    | add _ _ hi hj => simp only [map_add]; exact hi.add hj
    | smul c _ hi => simp only [map_smul]; exact hi.smul_grid c
    | edge m =>
      simpa [Frame.extendLine] using! (p.rel (t := ⟨x⟩) (u := ⟨y⟩) m)
  refine ⟨{
    packet t := p.packet t.obj
    l := p.left.onLine.map
    r i := (p.right i).onLine.map
    rel {t u} f := H (Line.level t) (Line.level u) f
  }, rfl, ?_⟩
  filter_upwards [hp] with i hi
  rw [← hi]
  rfl

end Emission

namespace PIT

open Supply

namespace Rack.Paired

variable {J : Type} (p : Paired C J)

@[instance_reducible]
def pos (w : Finset J) : L.Atom Grade :=
  ⟨deg (w.biUnion p.word), p.ped, p.ped', p.pedCross⟩

theorem take (w g) :
    C.CarRel p.pedCross p.pedCross (p.left.take w g) (fun i => (p.right i).take w g) := by
  unfold Frame.take
  dsimp only [left, right]
  by_cases e : deg (w.biUnion p.word) = g
  · simp only [dite_eq_left e]
    exact (p.grabRel w).regrade e
  · simp only [dite_eq_right e]
    exact C.zero ..

theorem walk [DecidableEq J] (w v) :
    C.EntRel (p.pos w) (p.pos v) (p.left.walk w v) (fun i => (p.right i).walk w v) :=
  p.take _ _

end Rack.Paired

namespace Grid.Paired

variable {n : ℕ} (p : Paired C n)

@[instance_reducible]
def peg : L.Atom Grade := ⟨deg p.anchor, p.aux, p.aux', p.auxCross⟩

@[instance_reducible]
def pkt (t : ℚ) : L.Pkt Grade :=
  ⟨Box.idx n p.k t, fun u => p.peg.mul (p.rack.pos (Box.keys n _ t u))⟩

theorem path (t s v) :
    C.MatRel (p.pkt t) (p.pkt s) (p.left.path t s v) (fun i => (p.right i).path t s v) := by
  intro a b
  dsimp only [Mat.at, Frame.path, left, right]
  by_cases h : Box.Shifts n p.k (t := t) (s := s) v a b
  · simp only [ite_eq_left h]
    exact (p.rack.walk (Box.keys n _ t a) (Box.keys n _ s b)).wl p.peg
  · simp only [ite_eq_right h]
    exact C.ent_zero ..

end Grid.Paired

namespace Atlas

namespace Frame

omit [Serre.Available]

variable (F : Frame R d)

@[instance_reducible]
def spool (l : List σ) : Emission.Frame B R (MonoLine ℚ d) where
  packet t := F.pktList l t.level
  map m := F.crossList m l

@[instance_reducible]
def spoolAxis (a : σ) : Emission.Frame B R (MonoLine ℚ d) where
  packet t := (F.axis a).pkt (t.level a)
  map m := (F.axis a).path _ _ (Monom.pow m a)

theorem spool_nil : F.spool [] = ⟨fun _ => F.origin, fun _ => Mat.id _ _ _⟩ := by
  simp only [spool, crossList]
  rfl

theorem spool_cons (a l) :
    F.spool (a :: l) = (F.spool l).weave (F.spoolAxis a) := by
  simp only [spool, crossList]
  rfl

end Frame

namespace Paired

variable (p : Paired C d)

theorem spoolAxis (a) :
    Emission.Match C (p.left.spoolAxis a) (fun i => (p.right i).spoolAxis a) :=
  ⟨{
    packet t := (p.axis a).pkt (t.level a)
    l := (p.left.spoolAxis a).map
    r i := ((p.right i).spoolAxis a).map
    rel m := (p.axis a).path _ _ (Monom.pow m a)
  }, rfl, Eventually.of_forall (fun _ => rfl)⟩

theorem spool (l) :
    Emission.Match C (p.left.spool l) (fun i => (p.right i).spool l) := by
  induction l with
  | nil =>
    simp only [Frame.spool_nil]
    exact ⟨{
      packet _ := p.origin
      l _ := Mat.id _ _ _
      r _ {_ _} _ := Mat.id _ _ _
      rel _ := C.mat_id _
    }, rfl, Eventually.of_forall (fun _ => rfl)⟩
  | cons a _ ih =>
    simp only [Frame.spool_cons]
    exact ih.weave (p.spoolAxis a)

theorem reel [Finite σ] :
    Emission.Match C p.left.reel (fun i => (p.right i).reel) :=
  (p.spool (order σ)).onLine

end Paired

/-- If two atlas frames match across a lens, so do their associated reels. -/
theorem Matched.reel [Finite σ] {F : Frame R d} {F'} (h : Matched C F F') :
    Emission.Match C F.reel (fun i => (F' i).reel) := by
  obtain ⟨p, rfl, hp⟩ := h
  obtain ⟨q, hq, hq'⟩ := p.reel
  refine ⟨q, hq, ?_⟩
  filter_upwards [hp, hq'] with i hi hi'
  rw [hi]
  exact hi'

end Atlas
end PIT
end OAI.NumberTheory.Langlands.LatticeModifications
