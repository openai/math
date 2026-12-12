module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.TangentTails
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Transmission

/-!
# Transport of buffers by a transmission

A transmission relates a thermal engine, a broadcast and a classical
arena. Here a buffer on the engine induces a buffer on each, with
compatibility laws packaged as `Transmission.Buffered`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel
open CAT
open scoped unitInterval

open Circuit Filter Broadcast
open scoped Topology

namespace Broadcast

variable {B : Broadcast} [B.Buffered] {r : B.Reg}

instance : Tail (B.Early r) := inferInstanceAs (Tail (B r.X))
instance : WTail (B.Early r) := inferInstanceAs (WTail (B r.X))

instance : MassTail B.Early where
  tailNorm_run g x y s := tailNorm_run (X := B.S) g.e x y s
  tailNorm_pack_right x y z s := tailNorm_pack_right (X := B.S) x y z s

instance : Tail (B.Late r) := inferInstanceAs (Tail (UL _ _))
instance : WTail (B.Late r) := inferInstanceAs (WTail (UL _ _))

instance : MassTail B.Late :=
  inferInstanceAs (MassTail (Tangent (hyperfilter ℕ) (fun _ => Early B) Late.origins))

lemma Late.Lim.tailNorm {x y : ℕ → B r.X} {a b : B.Late r} (hx : Late.Lim x a) (hy : Late.Lim y b)
    (s : ℝ) :
    Tendsto (fun i => tailNorm (x i) (y i) s) (hyperfilter ℕ) (𝓝 (tailNorm a b s)) :=
  UL.Lim.tailNorm hx hy s

variable (B)

@[simp] lemma tailNorm_still {X : Type} [Alphabet X] (x y : B X) (s : ℝ) :
    tailNorm (B.still x) (B.still y) s = tailNorm x y s :=
  tendsto_nhds_unique ((B.lim_still x).tailNorm (B.lim_still y) s) tendsto_const_nhds

lemma tailNorm_anc (X : Type) [Alphabet X] (b t s : ℝ) :
    s * tailNorm (B.anc X b) (B.anc X t) s ≤ 100 * dist (B.anc X b) (B.anc X t) ^ 2 := by
  have hb := B.lim_anc X b
  have ht := B.lim_anc X t
  refine le_of_tendsto_of_tendsto ((hb.tailNorm ht s).const_mul s)
    (((hb.dist ht).pow 2).const_mul 100) ?_
  filter_upwards [eventually_bottom b, eventually_bottom t] with i hb ht
  exact Buffered.tailNorm_ghz X hb ht s

end Broadcast

variable {ι : Type} {w : Presentation.ThermalScale ι} {E : ThermalSystem w} {P : Pattern w}
    {B : Broadcast} {A : StateSpace}

/-- Compatibility predicate for any choice of buffers on all three sides. -/
class Transmission.Buffered (T : Transmission E P B A)
    [E.Buffered] [B.Buffered] [A.Buffered] : Prop where
  tailNorm_early {X : Type} [Alphabet X] (x y : B X) (s : ℝ) :
    tailNorm (T.early x) (T.early y) s * √(Real.log P.k) = tailNorm x y (s * √(Real.log P.k))
  tailNorm_put {X : Type} [Alphabet X] (x y : A X) (s : ℝ) :
    tailNorm (T.put x) (T.put y) s = tailNorm x y s

namespace CAT

variable {X : Type*} [MetricSpace X] [Space X] {Q : Prop}

/-- For spaces inhabited only under a condition. -/
@[implicit_reducible]
def Tail.glue (h : X → Q) (t : Q → Tail X) : Tail X where
  tailNorm x y := (t (h x)).tailNorm x y
  tailNorm_nonneg x := (t (h x)).tailNorm_nonneg x
  tailNorm_comm x := (t (h x)).tailNorm_comm x
  tailNorm_antitone x := (t (h x)).tailNorm_antitone x
  tailNorm_of_nonpos x := (t (h x)).tailNorm_of_nonpos x
  tailNorm_lip x := (t (h x)).tailNorm_lip x
  tailNorm_triangle x := (t (h x)).tailNorm_triangle x
  tailNorm_chord_le x := (t (h x)).tailNorm_chord_le x

lemma WTail.glue [WSpace X] (h : X → Q) (t : Q → Tail X)
    (wt : ∀ p, letI := t p; WTail X) :
    letI := Tail.glue h t
    WTail X := by
  let := Tail.glue h t
  constructor
  intro x
  exact (wt (h (x 1))).tailNorm_wCenter_le x

end CAT

namespace Broadcast.LimitEmbedding

variable (m : B.LimitEmbedding A) [B.Buffered]

@[implicit_reducible]
def tail (X : Type) : Tail (A X) :=
  Tail.glue A.alphabet fun _ => Tail.ofIsometry m.put m.isometry_put

lemma wTail (X : Type) :
    letI := m.tail X
    WTail (A X) :=
  WTail.glue _ _ fun _ => WTail.ofIsometry _ m.isometry_put m.wMap_put

lemma tailNorm_eq {X : Type} [Alphabet X] (x y : A X) (s : ℝ) :
    letI := m.tail X
    tailNorm x y s = tailNorm (m.put x) (m.put y) s := rfl

lemma massTail :
    letI := m.tail
    MassTail A.S := by
  let := m.tail
  constructor
  · intro X Y e x y s
    let := A.alphabet x
    let := A.alphabet (run e x)
    rw [m.tailNorm_eq, m.tailNorm_eq, m.put_run, m.put_run, tailNorm_run]
  · intro X Y x y z s
    let := A.alphabet x
    let := A.alphabet z
    rw [m.tailNorm_eq, m.tailNorm_eq, m.put_pack, m.put_pack, tailNorm_run, tailNorm_pack_right]

@[implicit_reducible]
def bufferedEmbedding : A.Buffered where
  tail := m.tail
  wTail := m.wTail
  massTail := m.massTail
  tailNorm_anchor X _ b t s := by
    let := m.tail
    rw [m.tailNorm_eq, ← m.dist_put, m.put_anchor, m.put_anchor]
    exact B.tailNorm_anc X b t s

end Broadcast.LimitEmbedding

namespace Broadcast.Link

variable (L : Link E P B) [E.Buffered]
local notation "ρ" => √(Real.log P.k)

@[implicit_reducible]
def tail (X : Type) : Tail (B X) :=
  Tail.glue B.alphabet fun _ =>
    Tail.ofScale L.early (Real.sqrt_pos.mpr P.log_pos)
      fun x y => (mul_comm ..).trans (L.dist_early x y)

lemma wTail (X : Type) :
    letI := L.tail X
    WTail (B X) :=
  WTail.glue _ _ fun _ => WTail.ofScale _ _ _ L.wMap_early

lemma tailNorm_eq {X : Type} [Alphabet X] (x y : B X) (s : ℝ) :
    letI := L.tail X
    tailNorm x y s = ρ * tailNorm (L.early x) (L.early y) (s / ρ) := rfl

lemma massTail :
    letI := L.tail
    MassTail B.S := by
  let := L.tail
  constructor
  · intro X Y e x y s
    let := B.alphabet x
    let := B.alphabet (run e x)
    rw [L.tailNorm_eq, L.tailNorm_eq, L.early_run, L.early_run, tailNorm_run]
  · intro X Y x y z s
    let := B.alphabet x
    let := B.alphabet z
    rw [L.tailNorm_eq, L.tailNorm_eq, L.early_pack, L.early_pack, tailNorm_run, tailNorm_pack_right]

private lemma rescale {c d f s : ℝ} (hc : 0 < c)
    (h : s/c * f ≤ 100 * d^2) :
    s * (c * f) ≤ 100 * (d * c)^2 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hc] at h
  linear_combination c * h

@[implicit_reducible]
def buffered : B.Buffered where
  tail := L.tail
  wTail := L.wTail
  massTail := L.massTail
  tailNorm_ghz X _ _ _ _ _ h h' s := by
    let := L.tail
    rw [L.tailNorm_eq, ← L.dist_early, L.early_ghz X h, L.early_ghz X h']
    exact rescale (Real.sqrt_pos.mpr P.log_pos)
      (ThermalSystem.Buffered.tailNorm_ghz (P.warm_block X) (P.kmul h) (P.kmul h') _)

end Broadcast.Link

namespace Transmission

variable (T : Transmission E P B A) [E.Buffered]

@[implicit_reducible]
def bufferedB : B.Buffered := T.toLink.buffered

@[implicit_reducible]
def bufferedA : A.Buffered :=
  letI := T.bufferedB
  T.toLimitEmbedding.bufferedEmbedding

lemma buffered_tr :
    letI := T.bufferedB
    letI := T.bufferedA
    T.Buffered := by
  let := T.bufferedB
  let := T.bufferedA
  constructor
  · intro X _ x y s
    rw [T.toLink.tailNorm_eq, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr P.log_pos).ne', mul_comm]
  · intros; rfl

end Transmission

end OAI.NumberTheory.Transcendence.Schanuel
