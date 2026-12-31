module

public import OAI.NumberTheory.Langlands.PagesBasic
public import OAI.NumberTheory.Langlands.SessionMove

/-!
# API for macroscopic panel sessions

Use `[Session.API]` and `S.spec`; for movements also `[Session.Moves]`, `S.ops`.
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace OAI.NumberTheory.Langlands.Panel.Session

variable {τ : Type} {U : UFrame τ} {Ω : τ → Type} (S : Session U Ω)

/-- Plain book on a block. -/
abbrev localBook {ι : τ → Type} (L : S.Layouts ι) (i) (j : ι i) :=
  (S.P i).book ((L i).split.block j).obj

structure Spec : Prop where
  rep_eval {ι : τ → Type} [∀ i, Finite (ι i)] {L : S.Layouts ι} (hL : S.Clean L)
      {x} (hx : S.Calm x) :
      S.cuts.lim.Rep (fun i => (S.P i).eval (L i) (x i)) (S.eval L x)
  rep_book {z} (hz : S.Mild z) :
      S.cuts.lim.Rep (fun i => (S.P i).book (S.X i) (z i)) (S.book z)
  /-- Together with `.rep_eval` this determines the score from the layout levels. -/
  cut_eval {ι : τ → Type} [∀ i, Finite (ι i)] {L : S.Layouts ι} (hL : S.Clean L)
      {x} (hx : S.Calm x) (t : ℝ) :
      S.cuts.lim (fun i => ((S.P i).eval (L i) (x i)).ge t) =
      S.cuts.lim (fun i => ((S.P i).J.relMap (L i).pack).push
        (((S.P i).mix (L i).split (x i)).ge t))
  refines {ι : τ → Type} [∀ i, Finite (ι i)] {L : S.Layouts ι} (hL : S.Clean L)
      {κ : τ → Type} [∀ i, Finite (κ i)] {M : S.Layouts κ} (hM : S.Clean M)
      {f} (h : S.Refines L M f) {x} (hx : S.Calm x) :
      S.eval L (fun i => x i ∘ f i) = S.eval M x
  eval_book {ι : τ → Type} [∀ i, Finite (ι i)] {L : S.Layouts ι} (hL : S.Clean L)
      {z} (hz : S.Mild z) :
      S.eval L (fun i _ => z i) = S.book z
  scale {ι : τ → Type} [∀ i, Finite (ι i)] {L : S.Layouts ι} (hL : S.Clean L)
      {x} (hx : S.Calm x) {t : ℝ} (ht : 0 ≤ t) :
      dilate t (S.eval L x) = S.eval L (fun i j => (x i j).scale t)
  pair {ι : τ → Type} [∀ i, Fintype (ι i)] {L : S.Layouts ι} (hL : S.Clean L)
      {x y} (hx : S.Calm x) (hy : S.Calm y) :
      Tendsto (fun i => ∑ j, pairing (S.localBook L i j (x i j)) (S.localBook L i j (y i j)))
        U.f (𝓝 (pairing (S.eval L x) (S.eval L y)))
  dist_add {ι : τ → Type} [∀ i, Fintype (ι i)] {L : S.Layouts ι} (hL : S.Clean L)
      {x y z} (hx : S.Calm x) (hy : S.Calm y) (hz : S.Calm z) :
      Tendsto (fun i => ∑ j, dist (coneAdd (S.localBook L i j (x i j))
        (S.localBook L i j (y i j))) (S.localBook L i j (z i j)) ^ 2)
        U.f (𝓝 (dist (coneAdd (S.eval L x) (S.eval L y)) (S.eval L z) ^ 2))

class API : Prop where
  spec {τ : Type} {U : UFrame τ} {Ω : τ → Type}
    [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    (S : Session U Ω) : S.Spec

theorem spec [API] [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] : S.Spec :=
  API.spec S

/-- Compatibility of a movement with plain books and gates. -/
structure Carries (T : Session U Ω) (r : CutSeq.Ray S.cuts T.cuts) : Prop where
  book {z} (hz : S.Mild z) : r (S.book z) = T.book z
  gate (e x) : r (S.gate e x) = T.gate e (r x)

/-- Compatibility with a pair of layouts. -/
structure Tracks (T : Session U Ω) (r : CutSeq.Ray S.cuts T.cuts)
    {ι : τ → Type} [∀ i, Finite (ι i)] (L : S.Layouts ι) (M : T.Layouts ι) : Prop where
  eval {x} (hx : S.Calm x) : r (S.eval L x) = T.eval M x
  turn (e x) : r (S.turn L e x) = T.turn M e (r x)
  split {x} (hx : S.SplitScore L x) : T.SplitScore M (r x)

structure Ops : Prop where
  gate (e) : (S.gate e).Rigid
  gate_one (z) : S.gate 1 z = z
  gate_mul (e d z) : S.gate (e * d) z = S.gate d (S.gate e z)
  turn {ι : τ → Type} [∀ i, Finite (ι i)] {L : S.Layouts ι} (hL : S.Clean L)
      (e) : (S.turn L e).Rigid
  turn_const {ι : τ → Type} [∀ i, Finite (ι i)] {L : S.Layouts ι} (hL : S.Clean L)
      (e : ∀ i, Equiv.Perm (Ω i)) (z) :
      S.turn L (fun i _ => e i) z = S.gate e z
  turn_mul {ι : τ → Type} [∀ i, Finite (ι i)] {L : S.Layouts ι} (hL : S.Clean L)
      (e d z) : S.turn L (e * d) z = S.turn L d (S.turn L e z)
  turn_refines {ι : τ → Type} [∀ i, Finite (ι i)] {L : S.Layouts ι} (hL : S.Clean L)
      {κ : τ → Type} [∀ i, Finite (κ i)] {M : S.Layouts κ} (hM : S.Clean M)
      {f} (h : S.Refines L M f) (e : ∀ i, κ i → Equiv.Perm (Ω i)) (z) :
      S.turn L (fun i => e i ∘ f i) z = S.turn M e z
  turn_eval {ι : τ → Type} [∀ i, Finite (ι i)] {L : S.Layouts ι} (hL : S.Clean L)
      {x} (hx : S.Calm x) (e) :
      S.turn L e (S.eval L x) = S.eval L (fun i j => (x i j).comap (e i j))
  splitCone {ι : τ → Type} [∀ i, Finite (ι i)] {L : S.Layouts ι} (hL : S.Clean L)
      : IsGeoCone {x | S.SplitScore L x}
  splitClosed {ι : τ → Type} [∀ i, Finite (ι i)] {L : S.Layouts ι} (hL : S.Clean L)
      : IsClosed {x | S.SplitScore L x}
  split_refines {ι : τ → Type} [∀ i, Finite (ι i)] {L : S.Layouts ι} (hL : S.Clean L)
      {κ : τ → Type} [∀ i, Finite (κ i)] {M : S.Layouts κ} (hM : S.Clean M)
      {f} (h : S.Refines L M f) {z} (hz : S.SplitScore L z) :
      S.SplitScore M z
  split_eval {ι : τ → Type} [∀ i, Finite (ι i)] {L : S.Layouts ι} (hL : S.Clean L)
      {x} (hx : S.Calm x) :
      S.SplitScore L (S.eval L x)
  split_turn {ι : τ → Type} [∀ i, Finite (ι i)] {L : S.Layouts ι} (hL : S.Clean L)
      (e) {z} (hz : S.SplitScore L z) :
      S.SplitScore L (S.turn L e z)
  /-- On split flags, global invariance under groups implies independent invariance. -/
  independent {ι : τ → Type} [∀ i, Finite (ι i)] {L : S.Layouts ι} (hL : S.Clean L)
      (G : ∀ i, Subgroup (Equiv.Perm (Ω i))) {z} (hz : S.SplitScore L z)
      (h : ∀ e : ∀ i, Equiv.Perm (Ω i), (∀ i, e i ∈ G i) → S.gate e z = z)
      {e : ∀ i, ι i → Equiv.Perm (Ω i)}
      (he : ∀ᶠ i in U.f, ∀ j, e i j ∈ G i) :
      S.turn L e z = z
  convey {Y : ∀ i, S.C i} (hY : S.Suitable Y)
      {R : ∀ i, RelA (S.X i) (Y i)} (hr : S.Good R) :
      (S.convey hY R).Rigid
  convey_carries {Y : ∀ i, S.C i} (hY : S.Suitable Y)
      {R : ∀ i, RelA (S.X i) (Y i)} (hr : S.Good R) :
      S.Carries (S.focus Y hY) (S.convey hY R)
  convey_post {Y : ∀ i, S.C i} (hY : S.Suitable Y)
      {R : ∀ i, RelA (S.X i) (Y i)} (hr : S.Good R)
      {ι : τ → Type} [∀ i, Finite (ι i)] {L : S.Layouts ι} (hL : S.Clean L) :
      S.Tracks (S.focus Y hY) (S.convey hY R) L (fun i => (L i).post (R i))
  grade_size {Y : ∀ i, S.C i}
      {κ : τ → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]
      (G : ∀ i, Grading (S.X i) (Y i) (κ i)) :
      S.Suitable Y
  grade {Y : ∀ i, S.C i} (hY : S.Suitable Y)
      {κ : τ → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]
      (G : ∀ i, Grading (S.X i) (Y i) (κ i)) :
      (S.grade hY G).Sound
  grade_carries {Y : ∀ i, S.C i} (hY : S.Suitable Y)
      {κ : τ → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]
      (G : ∀ i, Grading (S.X i) (Y i) (κ i)) :
      S.Carries (S.focus Y hY) (S.grade hY G)
  grade_copies {Y : ∀ i, S.C i} (hY : S.Suitable Y)
      {κ : τ → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]
      (G : ∀ i, Grading (S.X i) (Y i) (κ i))
      {ι : τ → Type} [∀ i, Finite (ι i)] {L : S.Layouts ι} (hL : S.Clean L)
      {M : (S.focus Y hY).Layouts ι} (hM : (S.focus Y hY).Clean M)
      (hc : S.Copies G L M) :
      S.Tracks (S.focus Y hY) (S.grade hY G) L M

class Moves : Prop where
  ops {τ : Type} {U : UFrame τ} {Ω : τ → Type}
    [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    (S : Session U Ω) : S.Ops

theorem ops [Moves] [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] : S.Ops :=
  Moves.ops S

end OAI.NumberTheory.Langlands.Panel.Session
