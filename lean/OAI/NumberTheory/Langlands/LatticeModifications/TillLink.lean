module

public import OAI.NumberTheory.Langlands.LatticeModifications.Serves
import OAI.NumberTheory.Langlands.LatticeModifications.Certify
import OAI.NumberTheory.Langlands.LatticeModifications.Stairs

/-! # Tickets from matching abaci -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Lab Probe
open scoped Ac

variable {H J : Heart} {r x y : ℝ}

/-- Comparing rolls over hearts H J via a common heart,
with rate r from source scale x to target scale y. -/
def Roll.Faired {G : Graph} {T : Type} [SmallCategory T]
    (H J : Heart) (R : Roll G T H.C) (S : Roll G T J.C)
    (x y r : ℝ) :=
  ∃ (N : Heart) (A : AF H.C N.C) (B : AF J.C N.C) (a b : ℝ),
    A.Scales a ∧ B.Scales b ∧ 0 < a ∧ 0 < b ∧
    Nonempty ((S.post B.inRoll).Match (R.post A.inRoll)) ∧
    x*a/(y*b) = r

namespace Roll.Faired

variable {G : Graph} {T : Type} [SmallCategory T] {R : Roll G T H.C}

theorem identical {S : Roll G T H.C} (h : S.Match R) :
    Faired H H R S x y (x/y) :=
  ⟨H,_,_,_,_,AF.scales_id _,AF.scales_id _,one_pos,one_pos,⟨h⟩,by rw [mul_one,mul_one]⟩

theorem along {S : Roll G T J.C} {A : AF H.C J.C} {a}
    (f : A.Scales a) (p : 0 < a)
    (h : S.Match (R.post A.inRoll)) :
    Faired H J R S x y (x*a/y) :=
  ⟨J,_,_,_,_,f,AF.scales_id _,p,one_pos,⟨h⟩,by rw [mul_one]⟩

end Roll.Faired

variable {ι κ σ : Type} [Fintype σ] {d : σ → ℕ} {L : Lab ι} {K : Lab κ}
    {s : Stencil σ ι} {t : Stencil σ κ} {p : Route ι κ}

namespace Roll.Faired

variable {A : Scene L} {m : Seal.Mode} {R : Roll A.seed (Line ℚ d) H.C}
    {S : Roll A.seed (Line ℚ d) J.C} [CanvasLaw] (h : Roll.Faired H J R S x y r)
    (a : A.Ready) {b} (ab : (A.sec m).P.Bench b) (c : s.Covers L) (k : R.High)
    (f : (A.sec m).Feeds (A.gen m) s R x)
    {V : Venue K} {g : A.seed.Rep V.C.Obj}
    (u : ∀ w, t.route w = p (s.route w))
include h a ab c k f u

theorem sold [PackLaw] (v : V.License L p) (e : V.Serves g t S y) :
    A.SoldAt m V p g r := by
  obtain ⟨N,F,_,_,_,α,β,i,j,⟨z⟩,rfl⟩ := h
  exact a.sold_serves (H := N) (R := R.post F.inRoll) ab c k (f.post α i) v u
    ((e.post β j).restrict z)

theorem points [Finite ι] {b'} (v : V.P.Bench b') (w : V.Seated m)
    (d : V.P.Admits L p) (e : V.Feeds g t S y) :
    A.Points m V p g r (A.enter m V p g) := by
  obtain ⟨N,F,_,_,_,α,β,i,j,⟨z⟩,rfl⟩ := h
  exact a.points_feeds (H := N) (R := R.post F.inRoll) ab c k (f.post α i)
    v w d u ((e.post β j).restrict z)

end Roll.Faired

namespace PIT

variable {I I' D E : Type} [AddCommGroup D] [AddCommGroup E]
    {M : Machine I} {N : Machine I'} (B : Playbill M D ι) (C : Playbill N E κ)
    (f : B.seeds.Map C.seeds)

/-- Two abaci line up along an indicated route and seed map, with high
cover on L at source. -/
structure TillLink (L : Lab ι) (p : Route ι κ) (r : ℝ) where
  σ : Type
  [finite : Fintype σ]
  d : σ → ℕ
  s : Stencil σ ι
  t : Stencil σ κ
  route (w) : t.route w = p (s.route w)
  covers : s.Covers L
  a : Abacus M D (Line ℚ d)
  b : Abacus N E (Line ℚ d)
  x : ℝ
  y : ℝ
  src : a.Valid B s x (.id _)
  tgt : b.Valid C t y f
  high : (a.roll B).High
  faired : Roll.Faired B.reader.heart C.reader.heart
    (a.roll B) ((b.roll C).pre f) x y r

attribute [instance] TillLink.finite

variable {B C f}

theorem Abacus.Valid.high {a : Abacus M D (Line ℚ d)}
    (k : a.Valid B s x (.id _))
    {b} (h : B.Stocked b)
    (e : s.route.Enters (orthant σ) B.test.cone) :
    (a.roll B).High := by
  intro x
  refine (h.high k.calibrated.pencil e x).mono fun t u => ?_
  -- Rewrite the tag rather than identifying definitionally through stamp
  have v (b : Stamp M) :
      (b.sheet D * B.grove.sheet x * a.ruler.sheet t).tag =
        (B.grove.sheet x * a.ruler.sheet t).tag :=
    congrArg (· + (a.ruler.sheet t).tag) (zero_add (B.grove.sheet x).tag)
  change B.edict.head.Live (B.stamp.sheet D * B.grove.sheet x * a.ruler.sheet t).tag at u
  change B.edict.head.Live (a.stamp.sheet D * B.grove.sheet x * a.ruler.sheet t).tag
  rw [v] at u ⊢
  exact u


namespace TillLink

-- Control cost of definitional equalities
set_option backward.isDefEq.lazyProjDelta false

variable [CanvasLaw] [CastLaw] [Test.RFLaw]
    (h : TillLink B C f L p r) {n u}
    (v : B.Polished L n) (w : C.Polished K u)
    (m m' : Seal.Mode)
include h v w

theorem shadow [PackLaw]
    {Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint C.reader.heart} (e : Y.Master) {k : C.test.Feasible Y.metal.C}
    (safe : p.Safe L C.test.cone) :
    (B.scene L).SoldAt m (C.test.venue Y.metal.price k) p ((C.studio.shadow Y).pre f) r := by
  have := v.rich.finite
  have := w.rich.finite
  exact h.faired.sold v.valid.ready (v.valid.bench m) h.covers h.high
    (v.feeds m h.src) h.route
    ((Venue.staffed (w.valid.priced e.toGood).bench).license safe)
    (w.serves e h.tgt)

theorem sold [PackLaw] (safe : p.Safe L K) :
    (B.scene L).SoldAt m ((C.scene K).sec m') p (((C.scene K).gen m').pre f) r := by
  have := v.rich.finite
  have := w.rich.finite
  exact h.faired.sold v.valid.ready (v.valid.bench m) h.covers h.high
    (v.feeds m h.src) h.route
    ((Venue.staffed (w.valid.bench m')).license safe)
    (w.feeds m' h.tgt).serves

theorem points (e : ((C.scene K).sec m').P.Admits L p) (le : m ≤ m') :
    (B.scene L).Points m ((C.scene K).sec m') p (((C.scene K).gen m').pre f) r
      ((B.scene L).enter m ((C.scene K).sec m') p (((C.scene K).gen m').pre f)) := by
  have := v.rich.finite
  exact h.faired.points v.valid.ready (v.valid.bench m) h.covers h.high
    (v.feeds m h.src) h.route
    (w.valid.bench m') (fun _ hz => (w.valid.ready.complete m' hz).mono le)
    e (w.feeds m' h.tgt)

end TillLink

end PIT

end OAI.NumberTheory.Langlands.LatticeModifications
