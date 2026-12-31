module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Arena
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj.Pool
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Pixel addressing on pooled lenses

Assume for now a split into panes (later from intersecting pixel masks), one
matched pair per nonzero-weight pane, carrying the prime and pixel addresses.
Then both the cost comparison and motion comparison of pulse transfer can
be assembled exactly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj

variable {g : Geo} {H L : Box} {A B C D : Alphabet}

/-- Pool comparing panels H and L. -/
abbrev PanelPool (g : Geo) (H L : Box) := Pool g.F (g.box .high H) (g.box .low L)

/-- Facets of a pool. -/
structure Facets (p : PanelPool g H L) where
  J : Type
  [fin : Fintype J]
  pane : J → Screen g.S
  res (j) : Beam p.screen (pane j)
  wt : J → ℝ
  prime : J → Nat.Primes
  hi : J → g.Addr
  lo : J → g.Addr

attribute [instance] Facets.fin

namespace Facets

variable {p : PanelPool g H L} (a : Facets p)

instance : Nonempty (Facets p) := by
  exact ⟨{ J := Empty, pane := Empty.elim, res := fun j => j.elim, wt := Empty.elim
           prime := Empty.elim, hi := Empty.elim, lo := Empty.elim }⟩

abbrev scene : Scene g.S a.J :=
  { p.screen with pane := a.pane, res := a.res, wt := a.wt }

/-- Crossing, using the *low* slot to see the board. -/
def crossing (j : a.J) : Crossing g where
  p := a.prime j
  low := a.lo j
  high := a.hi j
  screen := a.pane j
  beam := ((a.res j).comp p.right).comp (g.F.reduce _)

structure Aligned (S : Set Nat.Primes) : Prop where
  sound : a.scene.Sound
  sum : ∑ j, a.wt j = 1
  integral (w : Nat.Primes → ℝ) : ∑ j, a.wt j * w (a.prime j) = p.mean w
  ok (j) : 0 < a.wt j → Crossing.OK S L H (a.crossing j)

/-- Cost in the pooled screen using low addresses. -/
def cost (x : p.screen.Flag A) (F : g.Addr → g.S.Flag A) : ℝ :=
  -(x.pair (a.scene.draw (F ∘ a.lo)))

/-- Motion in the pooled screen using low addresses. -/
def motion (x : p.screen.Flag A) (k : g.Addr → A.Gate A) : ℝ :=
  dist x (a.scene.act (k ∘ a.lo) x)

/-- Board image in pooled screen from low. -/
def start (p : PanelPool g H L) (y : g.F.board.Flag A) :=
  p.right.flag ((g.F.reduce _).flag y)

/-- Pulse transform in pooled screen with high addresses. -/
def apply (b : Pulse g A B) (x : p.screen.Flag A) :=
  let z := p.screen.adjoin x b.fresh
  b.finish p.screen z (a.scene.act (b.gate ∘ a.hi) z)

/-- Pulsed point: starting with board image from low. -/
abbrev after (b : Pulse g A B) (y : g.F.board.Flag A) := a.apply b (start p y)

namespace Aligned

variable {a} {S : Set Nat.Primes} (h : a.Aligned S)

lemma res_start (a : Facets p) (y : g.F.board.Flag A) (j) :
    (a.res j).flag (start p y) = (a.crossing j).beam.flag y := rfl

include h

lemma res_after (b : Pulse g A B) (hf : 0 ≤ b.fraction) (hf' : b.fraction ≤ 1)
    (y : g.F.board.Flag A) (j) :
    (a.res j).flag (a.after b y) = (a.crossing j).after b y := by
  have hadd := (h.sound.exact j)
  unfold after apply Crossing.after Pulse.single Pulse.finish
  simp only [Score2.interp_eq _ _ hf hf', hadd.flag_add, Beam.flag_play,
    Beam.flag_scale, Beam.flag_adjoin, h.sound.res_act]
  rfl

lemma cost_sum (x : p.screen.Flag A) (u : g.S.Flag C)
    (F : g.Addr → g.S.Flag (A.prod C)) :
    a.cost (p.screen.adjoin x u) F =
      ∑ j, a.wt j * (a.crossing j).cost ((a.res j).flag x) u F := by
  rw [cost, h.sound.pair_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  erw [h.sound.res_draw, Beam.flag_adjoin, Crossing.cost, mul_neg]
  rfl

lemma motion_sq (x : p.screen.Flag A) (u : g.S.Flag C)
    (k : g.Addr → (A.prod C).Gate (A.prod C)) :
    a.motion (p.screen.adjoin x u) k ^ 2 =
      ∑ j, a.wt j * (a.crossing j).motion ((a.res j).flag x) u k ^ 2 := by
  rw [motion, h.sound.dist_sq_eq]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [h.sound.res_act, Beam.flag_adjoin]
  rfl

private lemma mono {f g' : a.J → ℝ} (hh : ∀ j, 0 < a.wt j → f j ≤ g' j) :
    ∑ j, a.wt j * f j ≤ ∑ j, a.wt j * g' j := by
  refine Finset.sum_le_sum (fun j _ => ?_)
  have hn : 0 ≤ a.wt j := h.sound.nonneg j
  rcases hn.eq_or_lt with hj | hj
  · simp [← hj]
  exact mul_le_mul_of_nonneg_left (hh j hj) hn

private lemma l2 {x y : a.J → ℝ} {X Y e : ℝ} (hX : X^2 = ∑ j, a.wt j * x j ^ 2)
    (hY : Y^2 = ∑ j, a.wt j * y j ^ 2) (hx : ∀ j, 0 ≤ x j) (hy : 0 ≤ Y)
    (he : 0 ≤ e) (hh : ∀ j, 0 < a.wt j → x j ≤ y j + e) : X ≤ Y + e := by
  have hav : (∑ j, a.wt j * y j)^2 ≤ Y^2 := calc
    _ ≤ (∑ j, a.wt j) * (∑ j, a.wt j * y j ^ 2) :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun j _ => h.sound.nonneg j)
        (fun j _ => mul_nonneg (h.sound.nonneg j) (sq_nonneg _))
        (fun j _ => by apply le_of_eq; ring)
    _ = _ := by rw [h.sum, one_mul, hY]
  have hav' := le_of_sq_le_sq hav hy
  refine le_of_sq_le_sq ?_ (add_nonneg hy he)
  rw [hX]
  calc
    _ ≤ ∑ j, a.wt j * (y j + e)^2 :=
      h.mono (fun j hj => pow_le_pow_left₀ (hx j) (hh j hj) _)
    _ = ∑ j, ((a.wt j * y j ^ 2 + (a.wt j * y j) * (2*e)) + a.wt j * e^2) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, h.sum, one_mul, ← hY]
      linarith only [mul_le_mul_of_nonneg_right hav' he]

variable (b : Pulse g A B) (hf : 0 ≤ b.fraction) (hf' : b.fraction ≤ 1)
    (y : g.F.board.Flag A) (u : g.S.Flag C) (u' : g.S.Flag D)
include hf hf'

/-- Transfer the pointwise crossing hypothesis on cost. -/
lemma compare_cost (F : g.Addr → g.S.Flag (A.prod C))
    (F' : g.Addr → g.S.Flag ((A.prod B).prod D)) (w : Nat.Primes → ℝ) (e k : ℝ)
    (test : ∀ t : Crossing g, Crossing.OK S L H t →
      t.cost (t.after b y) u' F' ≤ t.cost (t.beam.flag y) u F + e + k * w t.p) :
    a.cost (p.screen.adjoin (a.after b y) u') F' ≤
      a.cost (p.screen.adjoin (start p y) u) F + e + k * p.mean w := by
  rw [h.cost_sum, h.cost_sum]
  let f j := (a.crossing j).cost ((a.res j).flag (start p y)) u F
  calc
    _ ≤ ∑ j, a.wt j * (f j + e + k * w (a.prime j)) := by
      apply h.mono; intro j hj
      rw [h.res_after b hf hf']
      exact test _ (h.ok j hj)
    _ = ∑ j, (a.wt j * f j + a.wt j * e + k * (a.wt j * w (a.prime j))) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, h.sum,
        one_mul, ← Finset.mul_sum, h.integral]

/-- Transfer the pointwise crossing hypothesis on motion. -/
lemma compare_motion (K : g.Addr → (A.prod C).Gate (A.prod C))
    (K' : g.Addr → ((A.prod B).prod D).Gate ((A.prod B).prod D)) {e : ℝ} (he : 0 ≤ e)
    (test : ∀ t : Crossing g, Crossing.OK S L H t →
      t.motion (t.after b y) u' K' ≤ t.motion (t.beam.flag y) u K + e) :
    a.motion (p.screen.adjoin (a.after b y) u') K' ≤
      a.motion (p.screen.adjoin (start p y) u) K + e := by
  apply h.l2 (h.motion_sq ..) (h.motion_sq ..) (fun _ => dist_nonneg) dist_nonneg he
  intro j hj
  rw [h.res_after b hf hf', res_start]
  exact test _ (h.ok j hj)

end Aligned
end Facets

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj

/-!
## Closing the transfer rule

Suppose comparisons of offerings hold:

* after the pulse (in the pool), versus projected state (in low slot);
* in the reverse direction, starting state (in low slot) versus pulser's
  starting state (in pool).

Then to get a comparison in low slot, it suffices to have one in pool.
Pane-by-pane this comes to exactly the hypotheses on crossings.
-/

open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

instance (g : Geo) : Nonempty (Crossing g) :=
  ⟨⟨⟨2, Nat.prime_two⟩, g.C.tag 1, g.C.tag 1, g.F.board, .id _⟩⟩

namespace Proj

open Analysis.Langlands

open _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame

abbrev Facets.arena {g : Geo} {H L} {p : PanelPool g H L} (a : Facets p) : Arena g where
  J := a.J
  scene := a.scene
  addr := a.lo

variable {I : Type} {U : UFrame I}

abbrev joint (A B : I → Alphabet) : I → Alphabet := fun i => (A i).prod (B i)

abbrev Base (g : I → Geo) (A : I → Alphabet) := ∀ i, (g i).F.board.Flag (A i)

abbrev Fresh (g : I → Geo) (A : I → Alphabet) := ∀ i, (g i).S.Flag (A i)

abbrev Pulses (g : I → Geo) (A B : I → Alphabet) := ∀ i, Pulse (g i) (A i) (B i)

abbrev below (g : I → Geo) (L : I → Box) : Arenas g :=
  fun i => Arena.slot _ ((g i).box .low (L i))

abbrev above (g : I → Geo) (H : I → Box) : Arenas g :=
  fun i => Arena.slot _ ((g i).box .high (H i))

abbrev Pools (g : I → Geo) (H L : I → Box) :=
  ∀ i, PanelPool (g i) (H i) (L i)

variable (s : Frame U) {g : I → Geo} {A B C : I → Alphabet} {H L : I → Box}

abbrev Arenas.fresh (a : Arenas g) (x : a.Flags A) (D : Fresh g B) : a.Flags (joint A B) :=
  fun i => (a i).scene.adjoin (x i) (D i)

abbrev see (L : I → Box) (y : Base g A) : (below g L).Flags A :=
  fun i => ((g i).F.reduce _).flag (y i)

abbrev View (p : Pools g H L) := ∀ i, Facets (p i)

namespace View

variable {p : Pools g H L} (a : View p)

abbrev arena : Arenas g := fun i => (a i).arena

abbrev start (a : View p) (y : Base g A) : a.arena.Flags A :=
  fun i => Facets.start (p i) (y i)

abbrev after (b : Pulses g A B) (y : Base g A) : a.arena.Flags (joint A B) :=
  fun i => (a i).after (b i) (y i)

end View

structure Alignment (S : Set Nat.Primes) (w : Nat.Primes → ℝ) (d : ℝ)
    {p : Pools g H L} (a : View p) : Prop where
  aligned : ∀ᶠ i in U.f, (a i).Aligned S
  weight : Negligible s.M ((U.cls fun i => (p i).mean w) - U.std d)

/-- Hypotheses for closing a transfer, at a single low panel. -/
structure Bridge (S : Set Nat.Primes) (w : Nat.Primes → ℝ) (d : ℝ) (r : I → ℝ)
    (b : Pulses g A B) (y : Base g A) (z : Base g (joint A B))
    {p : Pools g H L} (a : View p) : Prop extends Alignment s S w d a where
  forward {C : I → Alphabet} (D : Fresh g C) : s.Tame D →
    Better s a.arena (a.arena.fresh (a.start y) D)
      (below g L) ((below g L).fresh (see L y) D)
  return_trip {C : I → Alphabet} (D : Fresh g C) : s.Soft r D →
    Better s (below g L) ((below g L).fresh (see L z) D)
      a.arena (a.arena.fresh (a.after b y) D)

/-- Transfer conditions on the board alone. -/
structure Back (H : I → Box) (q : (above g H).Flags A) (z : Base g A) : Prop where
  norm : s.CostLE (s.hd z 0) (s.hd q 0)
  pairing (D : Fresh g A) : s.Tame D →
    s.CostLE
      (s.hp q (fun i => (above g H i).scene.play (D i)))
      (s.hp z (fun i => (g i).F.board.play (D i)))
  movement {C : I → Alphabet} (f : ∀ i, Port (A i) (C i)) (k : ∀ i, (C i).Gate (C i)) :
    s.CostLE (U.cls fun i => portMotion (g i).F.board.toRack (z i) (f i) (k i))
      (U.cls fun i => portMotion (above g H i).scene.toRack (q i) (f i) (k i))

abbrev input (H : I → Box) (b : Pulses g A B) (y : Base g A) :
    (above g H).Flags (joint A B) := fun i => (b i).input (y i) (H i)

variable {s} {S : Set Nat.Primes} {w : Nat.Primes → ℝ} {d : ℝ} {r : I → ℝ}

lemma Better.neg_pair {a b : Arenas g} {x : a.Flags A} {y : b.Flags A}
    (h : Better s a x b y) (F : Test g A) (hf : s.Uniform F) :
    s.CostLE (U.cls fun i => -(x i).pair ((a i).draw (F i)))
      (U.cls fun i => -(y i).pair ((b i).draw (F i))) := by
  convert (h.pair F hf).neg using 1 <;> ultra with i <;> rfl

/-- A closure rule: deduce transfer from offerings and board estimates. -/
theorem transfer {b : Pulses g A B} {y : Base g A} {z : Base g (joint A B)}
    (hb : ∀ᶠ i in U.f, 0 ≤ (b i).fraction ∧ (b i).fraction ≤ 1)
    (hz : Back s H (input H b y) z)
    (bridges : ∀ L, s.Low L → ∃ (p : Pools g H L) (a : View p),
      Bridge s S w d r b y z a) :
    s.Transfer S w d r H b y z where
  norm := hz.norm
  pairing := hz.pairing
  port := hz.movement
  cost {L C C'} D D' F F' e k hL hD hD' hF hF' _ hk test := by
    obtain ⟨p, a, h⟩ := bridges L hL
    have hc := (h.forward D hD).neg_pair F hF
    have hc' := (h.return_trip D' hD').neg_pair F' hF'
    let m := U.cls fun i => (p i).mean w
    have hw : s.CostLE (k*m) (k*U.std d) := by
      apply CostLE.of_bound (hk.mul_negligible h.weight)
      unfold m
      exact le_of_eq (by ring)
    refine hc'.trans (CostLE.trans ?_ ((hc.add .rfl).add hw))

    let src i (t : Crossing (g i)) := t.cost (t.after (b i) (y i)) (D' i) (F' i)
    let tgt i (t : Crossing (g i)) := t.cost (t.beam.flag (y i)) (D i) (F i)
    obtain ⟨ε, hε, _, he⟩ := uniform_cost (s := s) src
      (fun i t => tgt i t + e.rep i + k.rep i * w t.p)
      (P := fun i => Crossing.OK S (L i) (H i))
      (fun t ht => by
        apply (test t ht).trans_le
        ultra with i; exact le_rfl)
    apply CostLE.of_bound hε
    unfold m
    ultra [hb, h.aligned, he] with i hbi hai hei
    rw [add_right_comm, add_assoc _ (e.rep i)]
    refine hai.compare_cost (b i) hbi.1 hbi.2 (y i) (D i) (D' i) (F i) (F' i) w
      (e.rep i + ε i) (k.rep i) (fun t ht => ?_)
    rw [← add_assoc, add_right_comm _ (ε i)]
    exact hei t ht
  motion {L C C'} D D' K K' e hL hD hD' he _ test := by
    obtain ⟨p, a, h⟩ := bridges L hL
    have hc := (h.forward D hD).motion K
    have hc' := (h.return_trip D' hD').motion K'
    refine hc'.trans (CostLE.trans ?_ (hc.add .rfl))

    let src i (t : Crossing (g i)) := t.motion (t.after (b i) (y i)) (D' i) (K' i)
    let tgt i (t : Crossing (g i)) := t.motion (t.beam.flag (y i)) (D i) (K i)
    obtain ⟨ε, hε, h0, htest⟩ := uniform_cost (s := s) src
      (fun i t => tgt i t + e.rep i)
      (P := fun i => Crossing.OK S (L i) (H i))
      (fun t ht => by
        apply (test t ht).trans_le
        ultra with i; exact le_rfl)
    apply CostLE.of_bound hε
    ultra [he, hb, h.aligned, htest] with i hei hbi hai hi
    rw [add_assoc]
    refine hai.compare_motion (b i) hbi.1 hbi.2 (y i) (D i) (D' i) (K i) (K' i)
      (add_nonneg hei (h0 i)) (fun t ht => ?_)
    rw [← add_assoc]
    exact hi t ht

end Proj
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
