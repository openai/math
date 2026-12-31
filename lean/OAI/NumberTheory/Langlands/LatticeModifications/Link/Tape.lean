module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Resonance
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Lamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pair

@[expose] public noncomputable section

/-!
## Tape — Inserting the weight of the paid chunks

We have chosen to charge the small positive floor along **all**
panels at each vote. This requires holding up the base offer
by an additional row of payments in the markup. Here are the
formulas for the public tape to be lifted vertically and
for the meter to work in physical units.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Insertion

variable {J C A I Node : Type*} [Fintype A]

namespace Dialect
variable [Fintype J] (D : Dialect J C A I)

/-- A (signed) credit to **add** to tape price, to get the final offer.
Convert from depth-program units into physical units at use site. -/
def supplement : ℝ :=
  D.offset * D.d + D.float - D.weight * D.offset - Fintype.card J * D.offset

lemma weight_nonneg : 0 ≤ D.weight := Nat.cast_nonneg _

end Dialect

variable [LinearOrder J] [Fintype J] [LinearOrder C]
    {D : Dialect J C A I}

/-- Top tape price. -/
def Soundings.price (s : Soundings D) : ℝ :=
  D.weight * s.pad + ∑ j, s.chunk j

namespace Speech
variable [Fintype C] [Nonempty C]

def offer (s : Speech A I) (D : Dialect J C A I) : ℝ :=
  (s.sounds D).price + D.supplement

structure Lit (s : Speech A I) (D : Dialect J C A I) : Prop where
  spot : s.Spot D
  chunk (t) : s.chunk D t = s.raw D t ∧ (s.grid D).bid t ≤ 2*D.unit
  hit : D.Hit (D.bias s.z) s.x
  chamber (k) : ¬ (s.tip D k).Flat → k.colors = (s.grid D).close D.τ

namespace Lit

variable {s : Speech A I} (f : D.Fit)
include f

variable {F : Forest I Node} {K} {ready : Node → I → Prop}

lemma lights [LinearOrder I] [Fintype I] [Nonempty J] [Nonempty I]
    {k} (h : ¬ (s.tip D k).Flat)
    (test : D.Test F K s.x ready)
    (well : D.Hit (D.bias s.z) s.x → D.offset + 3*D.unit ≤ s.cap) :
    s.Lit D :=
  let ⟨_,a,b⟩ := discount_forces f h test well
  ⟨b,b.inactive f test, a, fun _ h' => (discount_forces f h' test well).1⟩

variable (l : s.Lit D)
include l

omit f in
lemma uniq {j k} (a : ¬ (s.tip D j).Flat) (b : ¬ (s.tip D k).Flat) : j = k :=
  Knot.ext ((l.chamber _ a).trans (l.chamber _ b).symm)

lemma eq : s.offer D = D.offset * D.d +
    (D.float + D.weight * (D.σ * D.bias s.z none)) + ∑ t, (s.grid D).bid t := by
  simp only [offer,Soundings.price,sounds,Dialect.supplement,l.spot.pad f,
    fun t => (l.chunk t).1,raw, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

lemma bound : s.offer D ≤ D.peak D.float D.weight := by
  rw [l.eq f, Dialect.peak, ← add_assoc]
  exact add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((l.spot.slot f).2 _) D.weight_nonneg))
    ((Finset.sum_le_sum fun t _ => (l.chunk t).2).trans_eq (by simp))

lemma share (k : Knot J C D.d) :
    s.offer D - (s.tip D k).apex =
      D.float + D.weight * (D.σ * D.bias s.z none) +
        ∑ t ∈ k.paid, (s.grid D).bid t := by
  rw [l.eq f]
  change _ - (∑ t ∈ k.keep, s.chunk D t) = _
  simp only [fun t => (l.chunk t).1,raw,Knot.paid,Finset.sum_add_distrib,
    Finset.sum_const,k.card_keep f.enough,nsmul_eq_mul]
  rw [← Finset.sum_add_sum_compl k.keep (s.grid D).bid]
  ring

end Lit
end Speech

namespace Dialect

/-- Tangent-plus-normal fare, signing with signature t instead of i.
 Arguments after the plan: observed depths, speech.
 All in program units (multiply by a physical unit). -/
def route (D : Dialect J C A I) (w : A → ℝ) (tax : Option A → I → I → ℝ)
    (d : A → ℝ) (s : Speech A I)
    (v : Option A) (i t : I) : ℝ :=
  s.x v t + tax v i t + D.normal w d v

def vertex (D : Dialect J C A I) (k : Knot J C D.d) (j : J) : Option A :=
  (D.label (k.vote j)).1
def choice (D : Dialect J C A I) (k : Knot J C D.d) (j : J) : I :=
  (D.label (k.vote j)).2

/-- Bid after paying out balance. -/
def residual (D : Dialect J C A I) (w : A → ℝ) (tax : Option A → I → I → ℝ)
    [Fintype C] [Nonempty C] (s : Speech A I) (k : Knot J C D.d) : ℝ :=
  s.offer D - (s.tip D k).apex - D.balance (D.padded w tax) k

end Dialect

namespace Speech.Lit

variable [Fintype C] [Nonempty C] [LinearOrder I] [Fintype I] [Nonempty I] [Nonempty J]

lemma redeem {s : Speech A I} (f : D.Fit) (l : s.Lit D)
    (w : A → ℝ) (hw : ∀ i, 0 < w i) {tax} (h : D.Fits (D.padded w tax))
    (d : A → ℝ) (hd : ∀ i, d i = w i * (D.D + s.z i))
    {F : Forest I Node} {K} {ready : Node → I → Prop}
    (test : D.Test F K s.x ready)
    (k : Knot J C D.d) :
    ∃ n : J → Node, (∀ j, D.MayUse F K s.x ready (D.choice k j) (n j)) ∧
      let b := ∑ j ∈ k.paid, D.σ *
        D.route w tax d s (D.vertex k j) (D.choice k j) (F.idx (n j))
      D.residual w tax s k ≤ b ∧
        (¬ (s.tip D k).Flat → D.residual w tax s k = b ∧
          ∀ j ∈ k.paid, F.idx (n j) = D.choice k j) := by
  have : ∀ j, ∃ n, D.MayUse F K s.x ready (D.choice k j) n ∧
      (¬ (s.tip D k).Flat → F.idx n = D.choice k j) := by
    intro j
    obtain ⟨n,hr,hs,hb,hc,hl⟩ := test.for_meter l.hit (D.choice k j)
    refine ⟨n,⟨hr, fun ne => hs (le_of_not_gt ne),hb,hl⟩,
      fun nf => hc j (D.vertex k j) ?_⟩
    change _ ∈ (s.grid D).close _ _
    rw [← l.chamber k nf,Dialect.vertex,Dialect.choice,Prod.mk.eta,Equiv.symm_apply_apply]
    exact (k.chamber.nonempty j).choose_spec
  choose n hn near using this
  refine ⟨n,hn,?_⟩
  dsimp only [Dialect.residual, Dialect.vertex,Dialect.choice,Dialect.route]
  rw [← D.tab f w hw tax s d hd k (fun j => F.idx (n j)),
    l.share f, Canvas.balance,
    show (D.padded w tax).credit = D.float from rfl]
  rw [add_assoc,add_sub_assoc,sub_sub_eq_add_sub,← add_sub_assoc,
    add_sub_cancel_left,add_assoc, ← Finset.sum_add_distrib]
  constructor
  · exact add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
      le_sub_iff_add_le.mp (h.fair test (hn j) _ j))
  · intro nf
    refine ⟨congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_),fun j _ => near j nf⟩
    apply (sub_eq_iff_eq_add.mp ?_).symm
    rw [near j nf, Dialect.choice,h.at_target]
    exact Knot.vote_wins test.small.tau (l.chamber k nf) hj

end Speech.Lit
end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Record — The record on a single axle

Finite indexed family of axle charges, with vertical-program
conversion included at the root, physical conversion at the
tariff. A record is simply the desired set of soundings as a
function of normalized touches. It can be **heard** from a speech
(potentially after a choice of interpretation of the record).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open AG Space Wall Scene Axle Till _root_.CategoryTheory Insertion

variable {J C A I : Type} [Fintype A]
  [LinearOrder J] [Fintype J] [LinearOrder C]
  {D : Dialect J C A I}

abbrev Dialect.Track (D : Dialect J C A I) := Option (Knot J C D.d × Option Bool)

def Soundings.part (s : Soundings D) : D.Track → ℝ
  | none => s.price
  | some b => s.bill (.inr b)

variable {R : Roster} {S : Shape R} {L : Setting R} {F : FieldOver R.toGround}

structure Record (S : Shape R) (D : Dialect J C A I) where
  data : (clock S).Touch → Soundings D

namespace Record

variable (r : Record S D) (u : ℝ)

def cost (b : D.Track) (a : (clock S).Touch) :=
  u * (r.data a).part b

def Clear : Prop := ∀ b, Green (fun a => (r.data a).bill b)

variable {r u}

lemma green (c : r.Clear) (p : 0 < u) (hu : Cash u) (b : D.Track) :
    Green (r.cost u b) := by
  apply Green.mul hu p.le
  rcases b with _|b
  · exact Green.add (Green.mul (Cash.nat _) D.weight_nonneg (c (.inl none)))
      (Green.total fun j => c (.inl (some j)))
  · exact c (.inr b)

def Plays (r : Record S D) (w : Stand L S) (s : Spring F) (u : ℝ) :=
  ∀ b, w.Handles s (r.cost u b)

def Like (r : Record S D) (w : Stand L S) (s : Spring F) :=
  ∀ {z z'}, w.ReadsLike s z z' → r.data (s.read S z) = r.data (s.read S z')

variable [Fintype C] [Nonempty C]

structure Hears (r : Record S D) (a : (clock S).Touch) (t : Speech A I) : Prop where
  eq : r.data a = t.sounds D
  good : t.Good D
  support : 0 < t.cap → a.A.center a.x.2 = spot (Axle.zero S)

lemma Hears.nonneg {a} {t} (g : r.Hears a t) (f : D.Fit) (b) :
    0 ≤ (r.data a).part b := by
  rw [g.eq]
  rcases b with _|b
  · exact add_nonneg (mul_nonneg D.weight_nonneg (Speech.bound f g.good (.inl none)).1)
      (Finset.sum_nonneg fun j _ => (Speech.bound f g.good (.inl (some j))).1)
  · exact (Speech.bound f g.good (.inr b)).1

lemma Hears.cap {a} {t} (g : r.Hears a t) (f : D.Fit) (b)
    (ne : (r.data a).part b ≠ 0) : 0 < t.cap := by
  contrapose! ne
  rw [g.eq]
  have z (b) : (t.sounds D).bill b = 0 := le_antisymm
    ((Speech.bound f g.good b).2.trans
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ne))
    (Speech.bound f g.good b).1
  rcases b with _|b
  · have pad : (t.sounds D).pad = 0 := z (.inl none)
    have chunk (j) : (t.sounds D).chunk j = 0 := z (.inl (some j))
    simp only [Soundings.part,Soundings.price,pad,mul_zero,chunk, Finset.sum_const_zero,add_zero]
  · exact z (.inr b)

lemma plays {w : Stand L S} {s : Spring F}
    (f : D.Fit) (p : 0 < u) (hu : Cash u)
    (c : r.Clear) (h : ∀ a, IsAlgClosed a.A.K → ∃ t, r.Hears a t)
    (l : r.Like w s) :
    r.Plays w s u := by
  intro b
  refine ⟨green c p hu b,fun a alg => ?_,fun g => ?_⟩
  · obtain ⟨_,g⟩ := h a alg
    exact ⟨mul_nonneg p.le (g.nonneg f b),fun ne =>
      g.support (g.cap f b (right_ne_zero_of_mul ne))⟩
  · rw [cost,cost,l g]

end Record

end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Wax — Recording from the cone

A disc has groove maps describing the point on the central layer,
the displacement and the aperture constraint. The record is cut
from the cone polynomials; it replays with prices read instead from
a lift to full directions, through the Decodes criterion.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open AG Space Wall Axle _root_.CategoryTheory Insertion

variable {J C I : Type}
    {R : Roster} {S : Shape R} {O : Layer S} {f : Fan S}

abbrev Barrel (S : Shape R) : Space R.k := R.line ×ₛ R.meadow S.duo.Rung

abbrev Spin (S : Shape R) := (clock S.duo).Touch

structure Disc (O : Layer S) where
  point : Barrel S ⟶ O.space
  change_ : Barrel S ⟶ R.meadow S.Rung
  cap : Spin S → ℝ
  param_ (a : Spin S) : O.t.app (point.app a.x) = a.x.1

namespace Disc

variable (d : Disc O) (a : Spin S)

structure Valid : Prop where
  green : Green d.cap
  nonneg (a : Spin S) : 0 ≤ d.cap a
  pinned (a : Spin S) : 0 < d.cap a → a.A.center a.x.2 = spot (Axle.zero S.duo)

abbrev there := d.point.app a.x
abbrev step := d.change_.app a.x

variable {a} (w : f.Wrap) (h : (1:ℕ∞) ≤ O.level)

abbrev sail (a : Spin S) (y : S.sailSpace a.A.R) :
    (w.sailModel O h).farm.param.Touch where
  A := a.A
  x := (d.there a,y)
  hx := by
    change core.proj R.p _ (O.t.app (d.point.app a.x)) ≠ 0
    rw [d.param_]
    exact a.hx
  norm := by
    change a.A.val (a.A.ι (core.proj R.duo.p _ (O.t.app (d.point.app a.x)))) = 1
    rw [d.param_]
    exact a.norm

end Disc

structure Wax (w : f.Wrap) (h : (1:ℕ∞) ≤ O.level)
    (D : Dialect J C S.Panel I) where
  m : Bean (w.sailModel O h).farm.param.Touch (Option S.Panel) I
  P : ℝ
  u : ℝ
  t : Tables O (Option S.Panel) I

namespace Wax

variable {w : f.Wrap} {h : (1:ℕ∞) ≤ O.level} {D : Dialect J C S.Panel I}
    (v : Wax w h D) (d : Disc O)

def speech (a : Spin S) (y : S.sailSpace a.A.R) :=
  D.say f v.u a.A (d.step a) (d.cap a) (marks v.m v.u (d.sail w h a y))

variable [LinearOrder J] [Fintype J] [LinearOrder C] [Fintype C] [Nonempty C]

def record : Record S.duo D where
  data a := (D.display f v.u v.t a.A (d.step a) (d.there a) (d.cap a)).sounds D

variable [LinearOrder I]

structure Ready : Prop where
  clean : D.Clean v.m v.P v.u
  law : v.m.Law
  decodes : Decodes w h v.m D v.u v.t

namespace Ready

variable {v d} (r : v.Ready) (g : d.Valid)
include r g

lemma clear : (v.record d).Clear :=
  fun b => D.bill_green f r.clean.toFit r.clean.cash r.clean.trial.money
    r.clean.rat r.decodes.toCash d.change_ d.point g.green b

lemma hears (a : Spin S) (alg : IsAlgClosed a.A.K) {y}
    (e : Bridle (S:=S) y (d.step a)) :
    (v.record d).Hears a (v.speech d a y) where
  eq := r.decodes.replay (d.sail w h a y) alg (d.step a) e (g.nonneg a)
  good :=
    Dialect.say_good r.clean.trial.money (by linarith only [r.clean.depth])
      (g.nonneg a) (fun _ _ => div_nonneg (r.law.values ..) r.clean.trial.money.le)
  support := g.pinned a

lemma plays {F : FieldOver R.toGround} {L : Setting R.duo} [HarnessLaw S]
    {p : Stand L S.duo} {s : Spring F}
    (l : (v.record d).Like p s) :
    (v.record d).Plays p s v.u := by
  refine Record.plays r.clean.toFit r.clean.trial.money r.clean.rat
    (r.clear g) (fun a alg => ?_) l
  obtain ⟨y,⟨e⟩⟩ := HarnessLaw.lift (S:=S) a.A alg (d.step a)
  exact ⟨_,r.hears g a alg e⟩

end Ready
end Wax
end OAI.NumberTheory.Langlands.LatticeModifications.Link
