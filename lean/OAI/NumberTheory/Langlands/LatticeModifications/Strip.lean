module

public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Post

/-!
# A rectangular strip for observations

Around a campaign bill on a pair of ordinary slots, at fixed marker
depth. Product footprint on both labels and both strings.

On a prime bill, **all** pairs of labels in its footprint match,
with an actual mask ticket. The read is constant throughout the
raw strip, already at its larger size (plateau depth), when using
purity tests for the sticker. This will let us replace "pays on
the strip" entailments by finitely many product price tests.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Airspace

open Sampling
open Worth Wall Wall.Duo Scene Campaign Filter _root_.Topology FieldSetup.Scope AG Set

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {s : Spire l} {Ω : Set (Offset S.n F)} {hΩ : Ω.Nonempty}
  (a : Airspace s) (P : Dome (l.imprint hΩ) a.fan) (n : ℕ)

variable (Ω) in
abbrev Note := Bill a.scene.duo.Strings (l.Imprint Ω) (Poster l Swivel.B)

def side (x : s.Pair) (b : Bool) : s.q.Pair := if b then x.2 else x.1

def strip (b : a.Note Ω) (c : ℝ) : Set s.Pair :=
  {x | b.foot.Trace (fun i => (side x i.1).label) ∧ a.pair x ∈ a.scene.duo.ball b.x c}

lemma mem_strip {b : a.Note Ω} {x} {c} :
    x ∈ a.strip b c ↔
      x.1.label ∈ (b.foot (false,())).trace ∧ x.2.label ∈ (b.foot (true,())).trace ∧
      a.pair x ∈ a.scene.duo.ball b.x c := by
  refine ⟨fun h => ⟨h.1 (false,()),h.1 (true,()),h.2⟩, ?_⟩
  rintro ⟨L,R,e⟩
  refine ⟨?_,e⟩
  rintro ⟨_|_,⟨⟩⟩
  exacts [L,R]

lemma strip_anti (b : a.Note Ω) : Antitone (a.strip b) :=
  fun _ _ le _ h => ⟨h.1,a.scene.duo.antitone_ball b.x le h.2⟩

/-- The bill's listed price is exact everywhere in the strip. -/
def Flat (post : l.Imprint Ω → a.scene.duo.Strings → ℝ) (g : s.Pair → ℝ)
    (c : ℝ) (b : a.Note Ω) :=
  ∀ z ∈ b.sel, ∀ x ∈ a.strip b c, g x = post z b.x

variable {a P n} {j : ℝ} {d : P.Fees} {f : s.Pair → ℝ} {k : Mask S}

lemma Card.flat_note (h : a.Card P n) (ink : a.Inks P n d f)
    {c : ℝ} (plat : letI := (l.imprint hΩ).action
      (a.sticker P n j d).Plateau a.scene.duo.ball c)
    {b : a.Note Ω} (hon : (ticketed l Ω k).Honest b.toPacket)
    (prime : (ticketed l Ω k).Prime b.toPacket)
    (cost : ∀ z ∈ b.sel, ∀ y ∈ b.sel,
      a.post P n j d z b.x = a.post P n j d y b.x) :
    a.Flat (a.post P n j d) (a.reading n k j f) c b := by
  intro z hz x hx
  obtain ⟨y,hy,e⟩ := prime _ hx.1
  rw [cost z hz y hy, ← h.reading_mark ink j
    (congrFun e (false,())) (congrFun e (true,())) (hon.bounded.1 hy)]
  exact plat _ _ _ hx.2

end OAI.NumberTheory.Langlands.LatticeModifications.Airspace

namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth.Swivel

open Campaign Filter Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}
  {r : Station I l y} {A : Badges} {s : Spire l} {a : Airspace s}
  (h : Swivel r A a) {Ω : Set (Offset S.n F)}

lemma trace_eventually (st : ∀ i, s.Stays (r.v i))
    {N : Layout l y A.slots} (ready : ∀ᶠ i in U.f, N.Ready (r.v i))
    {v : Viewport U} (one : ∀ i, v.width i = 1)
    {b : a.Note Ω} {d : ℝ} (pos : 0 < d)
    {x} (hx : x ∈ (h.watch.stand h.views N b).sky r A v (d • 1)) :
    ∀ᶠ e in x.f,
      (h.pair (st e.1) e.2).1.label ∈ (b.foot (false,())).trace ∧
      (h.pair (st e.1) e.2).2.label ∈ (b.foot (true,())).trace := by
  change ∀ᶠ e in x.f, e ∈ (h.watch.stand h.views N b).jobs r A v.width (d • 1) at hx
  filter_upwards [hx,x.tendsto.eventually ready] with e he hr
  have zone := he.2
  rw [one, one_smul, show (d • 1 : _ → ℝ) = fun _ => d by ext; simp] at zone
  have p := (hr.of_zone pos zone).2
  rw [h.pair_left_label,h.pair_right_label]
  exact ⟨p (false,()),p (true,())⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Worth.Swivel
