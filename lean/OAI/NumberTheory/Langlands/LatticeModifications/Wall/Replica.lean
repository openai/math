module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Label

/-!
# Re-recording the parameters of a plate
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space Mint uBranch SlotLevel

namespace Badge
variable {R : Roster} {S : Shape R} {A : R.Alg} [PerfectRing A R.p]
  (b : Badge S A) (i : R.I) {w : List (Step R.n R.E)} (ew : (S.profile i).word = w)

def leaf (ew : (S.profile i).word = w) (t l : ℕ∞) :
    uBranch R.p R.k R.σ w t l A :=
  ew ▸ (b.slip t l).1 i

def stemEnd (ew : (S.profile i).word = w) :
    marked R.p R.k R.σ w A :=
  ew ▸ b.pole.1 i

lemma leaf_key (t l : ℕ∞) :
    (key ..).app (b.leaf i ew t l) =
      isoJet.ofGauge t (latSpace.std _ _ _ _) (ghostGauge.rat (b.g i))⁻¹ := by
  subst w; exact b.key_slip ..

lemma leaf_result (t l : ℕ∞) :
    (result ..).app (b.leaf i ew t l) = b.stemEnd i ew := by
  subst w
  exact congrArg (fun z => z.1 i) (b.result_slip (t := t) (m := l))

lemma leaf_atlas {l m} (k : S.Fits m l) (t : ℕ∞) :
    (atlas ..).app (b.leaf i ew t m) = (S.voyage k i ew).app (b.low l) := by
  subst w
  exact congrArg (S.slot _ i).app (b.front_slip (t := t) k)

end Badge

def resetWord (R : Roster) [ChowBM R.k] [Biv (Space R.k)]
    {a : ℕ} {v w : List (Step R.n R.E)} (ew : v = w)
    (x : Op (bounded R.p R.k R.σ v a).toPt) :
    Op (bounded R.p R.k R.σ w a).toPt :=
  ew ▸ x

namespace Eon.Valid

variable {R : Roster} {S : Shape R} {a : ℕ} {q : Eon}

structure Stamp (h : q.Valid S a) (i : R.I) (w : List (Step R.n R.E)) (t l s : ℕ) : Prop where
  word : (S.profile i).word = w
  et : q.t = t
  el : q.m = l
  es : q.m + S.buffer = s

namespace Stamp

variable {h : q.Valid S a} {i : R.I} {w t l s} (r : h.Stamp i w t l s)

include r

lemma fits : S.Fits l q.l := by
  rw [← r.el]
  exact h.fits

lemma throttle : S.throttle l = s := by
  rw [← r.es, ← r.el]; rfl

abbrev level (r : h.Stamp i w t l s) : SlotLevel w where
  a := a
  t := t
  l := l
  s := s
  range := by rw [← r.et, ← r.el, ← r.word]; exact h.safe i
  room := S.voyageRoom i r.word r.throttle

abbrev route (r : h.Stamp i w t l s) :
    GD.Map (S.gd q.l) (r.level.world R.p R.k R.σ)
      (S.voyage r.fits i r.word) :=
  S.voyageMap r.fits i r.word r.throttle

abbrev leaf {A : R.Alg} [PerfectRing A R.p] (r : h.Stamp i w t l s) (x : Badge S A) :=
  x.leaf i r.word t l

variable [ReelBase R] [ChowBM R.k] [Biv (Space R.k)] [TrayAPI R.p R.k R.n R.E]
  {Y : Node R.k}

def facet : Node.Map (h.node i Unit) (r.level.plate R.p R.k R.σ) := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := r
  exact h.tapper i

abbrev tray := r.level.tray R.p R.k R.σ Unit

lemma strict : r.facet.Strict := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := r
  exact h.tapper_strict i

lemma arr (g : Y.Map (h.node i Unit)) :
    (g.trans r.facet).map.arr ≫ r.tray.map.arr =
      (h.grounded i g).arr ≫ r.route.arr := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := r
  exact h.tapper_arr i g

lemma lift {u : Y.Map (r.level.plate R.p R.k R.σ)}
    {v} {V : GD.Map Y.gd (S.gd q.l) v}
    (e : u.map.arr ≫ r.tray.map.arr = V.arr ≫ r.route.arr) :
    ∃ g : Y.Map (h.node i Unit), (h.grounded i g).arr = V.arr ∧ g.trans r.facet = u := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := r
  exact h.lift_tapper i e

lemma link {T : Shape R} {b : ℕ} {p : Eon} {g : p.Valid T b}
    {w' t' l' s'} (r' : g.Stamp i w' t' l' s')
    (low : Y.Map (h.node i Unit)) (high : Y.Map (g.node i Unit))
    {A : R.Alg} [PerfectRing A R.p]
    (z : Y.space A) {x : Badge S A} {y : Badge T A}
    (hx : x.low _ = (h.ground i low).app z)
    (hs : Sight ((low.trans r.facet).f.app z) ((high.trans r'.facet).f.app z)
      (fun k : R.JAll => r.leaf (k • x)) (fun k => r'.leaf (k • y))) :
    h.Link g i 1 some (low.f.app z) (high.f.app z) x y := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := r
  obtain ⟨rfl,rfl,rfl,rfl⟩ := r'
  apply h.link_sight i g hx
  simp only [one_mul]
  exact hs

variable [ReelLegend R] [Orientation R.k] [MarkerOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [EAPI R.k] [ReelTap R]

lemma petal (g : Y.Map (h.node i Unit)) (x : S.Scroll i a) :
    (g.trans r.facet).pull
      (r.level.petal R.p R.k R.σ (resetWord R r.word x)) = g.pull (h.legend i 0 x) := by
  rw [Node.Map.pull_trans]
  obtain ⟨rfl,rfl,rfl,rfl⟩ := r
  exact congrArg g.pull (h.tapper_petal i x)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Stamp
