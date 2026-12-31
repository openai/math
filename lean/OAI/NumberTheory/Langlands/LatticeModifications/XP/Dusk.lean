module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Career
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Couplet
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Port
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Flux
public import OAI.NumberTheory.Langlands.LatticeModifications.Stern

/-! # Matched wheels at twinkling years -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Supply Emission

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T}
  {b : U.Branch V} {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
  {F : Face} {a : ℚ} {m : S.Records} {n : T.Records}
  {σ : Type} [Finite σ]

namespace XP

variable {c : Calendar x b y}
  {t : Narrow x} {u : Narrow y} {f : σ → Fee}

abbrev Torches.use (t : Narrow x) (m : S.Records) (f : Fee) : Calendar.Rule x m :=
  fun i k => t.punch m i (mesh k * f.yaw)

lemma Twinkles.carries (h : Twinkles c F t u m n) (P : Blueprint) (f : Fee) :
    c.Carries m n F P (t.use m f) (u.use n f) := by
  filter_upwards [h] with i g
  intro hit k _ A chip v hv
  obtain ⟨w,r,e⟩ := (g hit).spark _ A chip.legal chip.fits chip.plain v hv.2.2 hv.1
  exact ⟨w,r,e.mono fun _ g => ⟨g.2,trivial,g.1⟩⟩

lemma Twinkles.wheels [PairMintLaw] [Service]
    (h : Twinkles c F t u m n) (st : c.Stable) (mat : c.Match m n)
    (left : t.Backed U F a m p s)
    (right : u.Backed V F a n q s)
    (live : ∀ i, (f i).Live F a) :
    ∃ (z : t.Wheel F m s f) (w : u.Wheel F n s f),
      t.Paid U F a f z ∧ u.Paid V F a f w ∧
      ∀ᶠ i in U.f, ∀ hit, Atlas.Matched ((c.day i).foot (m i) n hit).grade
        (z.atlas.frame i ()) (fun j => w.atlas.frame j ()) := by
  let P (i : σ) := (t.works F m s (f i)).blueprint
  have l := left.life.peer
  have r := right.life.peer
  obtain ⟨_,left⟩ := left
  obtain ⟨_,right⟩ := right
  exact mat.pair st (P := P)
    (o := (t.decree U F a m).toOrders) (f := head F a)
    (o' := (u.decree V F a n).toOrders) (f' := head F a)
    (u := t.use m ∘ f) (v := u.use n ∘ f)
    (left.factory l live) (right.factory r live).backs
    (fun _ => h.carries _ _) left.basic

open Probe Lab

variable {k : Shift x b y} {r : ℝ}

structure Shimmer (k : Shift x b y) (F : Face) (a : ℚ) (t : Narrow x) (u : Narrow y)
    (m : S.Records) (n : T.Records) (r : ℝ) (d : σ → ℕ) (l : Stencil σ (Option F)) where
  src : Abacus (x.machine m) ℚ (Line ℚ d)
  tgt : Abacus (y.machine n) ℚ (Line ℚ d)
  left : src.Valid (t.bill U F a m) l 1 (.id _)
  right : tgt.Valid (u.bill V F a n) l (1/r) (.id _)
  cue : (k.projector F m n).Cue src.stamp tgt.stamp
  cut : (k.projector F m n).Cut src.ruler.reel tgt.ruler.reel

namespace Shine

variable (h : Shine k p q s F a t u m n r)
include h

lemma shimmer [Service] [PairMintLaw] [Forge.DialLaw]
    (live : ∀ i, (f i).Live F a) :
    Nonempty (Shimmer k F a t u m n r (fun _ => F.light s) (Fee.stencil F f)) := by
  obtain ⟨co⟩ := h.toAir.couplet
  obtain ⟨z,w,l,r',mats⟩ := h.twinkles.wheels
    h.ignited.stable.calendar h.toAir.matches_calendar h.left h.right live
  have cut := Projector.Grid.cut (P := k.projector F m n)
    (r := z.atlas) (s := w.atlas) mats
  exact ⟨paid f z co.src, paid f w co.tgt,
    l.valid_at h.left ⟨co.src_mark,one_pos,co.src_scale⟩,
    r'.valid_at h.right ⟨co.tgt_mark,div_pos one_pos h.rate.pos,co.tgt_scale⟩, co.cue,
    cut⟩

end Shine

variable {d : σ → ℕ} {l : Stencil σ (Option F)}

namespace Torches

def beam (t : Narrow x) (U : UFrame I) (F : Face) (a : ℚ) (m : S.Records)
    (z : Abacus (x.machine m) ℚ (Line ℚ d)) :
    Rig (x.lot U F m) (head F a).eff (Line ℚ d) :=
  ⟨z.stamp.batch, z.ruler.reel, (z.roll (t.bill U F a m)).live⟩

def post (t : Narrow x) (U : UFrame I) (F : Face) (a : ℚ) (m : S.Records)
    (z : Abacus (x.machine m) ℚ (Line ℚ d)) :
    (t.beam U F a m z).Port (Option F) where
  tag c i := (z.plate (t.bill U F a m) c i).tag
  head := head F a
  duo := t.duo F a m
  reader := (t.bill U F a m).reader

lemma stated_yaw {z : Abacus (x.machine m) ℚ (Line ℚ d)}
    (h : z.Valid (t.bill U F a m) l r (.id _))
    (c) (i : Line ℚ d) :
    ((t.post U F a m z).tag c i).yaw = c.2 + l.label i.level none := by
  change 0 + c.2 + _ = _
  rw [zero_add, ← h.calibrated.label]
  rfl

end Torches

namespace Shimmer

variable (g : Shimmer k F a t u m n r d l)

lemma splice (h : Shine k p q s F a t u m n r) :
    Nonempty ((k.projector F m n).Splice (t.beam U F a m g.src) (u.beam V F a n g.tgt)) :=
  (Projector.sync g.cue g.cut ..).splice h.toAir.plugged.whole

lemma lines (h : Shine k p q s F a t u m n r) (ad : (k.projector F m n).Admits) :
    Projector.BanksAgree ad (t.post U F a m g.src) (u.post V F a n g.tgt) := by
  intro c i c' c'' _ _
  change (k.projector F m n).Lines
    ((t.duo F a m).cut ((t.post U F a m g.src).tag c' i).yaw false)
    ((u.duo F a n).cut ((u.post V F a n g.tgt).tag c'' i).yaw false)
  rw [Torches.stated_yaw g.left, Torches.stated_yaw g.right]
  filter_upwards [h.twinkles] with i tw hit
  exact (tw hit).coupon _ _

end Shimmer
end XP
end OAI.NumberTheory.Langlands.LatticeModifications
