module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Rig.Gates

/-!
# Averring graph-ideal membership using a rectangular factor

For the triangle inequality we have a background factor on a row
factoring, on its wire, through a rectangular binary operator
passing a contact test. We prove ideal-membership of the whole expression
whenever the whole expression passes commutator tests. As in the proof
of `fc:topos:triangle`, perform binary tensor division of the factor by
a gate put on another fresh row.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms

open _root_.CategoryTheory Shadow Context Function Scores Game
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {D : W.Denoms} (r : D.Rig) {c : Context G.Z}
  {a b U : Pattern G.Z}

variable {X Y Z T : W.C} {p : Setoid (Fin 2)} {i j : c.Label}

variable (D) in
/-- The factor goes through a rectangular binary operator passing
the soft test at these labels, with specified test profile. -/
def Through (i j : c.Label) (F : Pattern G.Z)
    (f : c.Pose → Mor X X) : Prop :=
  ∃ (Y Z : W.C) (l : c.Pose → Mor X Y) (d : G.Z → G.Z → Mor Y Z)
    (k : c.Pose → Mor Z X),
    D.Background c l ∧ D.Binary ⊥ d ∧ D.Background c k ∧
    G.Tests W.score.nu F d ∧ ∀ x, f x = l x ≫ₐ d (i.eval x) (j.eval x) ≫ₐ k x

variable [W.Laws] [D.Laws] [G.LambdaRules] [A.Top] [W.AmpPack]

/-- Binary tensor division, with growth. -/
theorem Binary.tensor_divide {f : G.Z → G.Z → Mor X Y}
    {d : G.Z → G.Z → Mor T T}
    (hf : D.Binary p f) (hd : D.Has U d) (pos : 0 < W.size T)
    (h : G.Soft W.score.nu U f) :
    ∃ q, D.Binary p q ∧ Quotient U (fun x y => Y ◁ₐ d x y) (fun x y => f x y ▷ₐ T) q := by
  rcases (W.size_nonneg Y).eq_or_lt with k|k
  · have z (g : Mor (X ⊗ₒ T) (Y ⊗ₒ T)) : g = 0 :=
      W.score.rank_eq_zero.mp (le_antisymm
        ((W.rank_le_tgt g).trans (by rw [W.size_tensor, ← k, zero_mul])) (W.score.rank_nonneg _))
    exact ⟨fun x y => f x y ▷ₐ T, hf.wr T, fun _ _ => (z _).trans (z _).symm, fun _ _ _ => z _⟩
  obtain ⟨_, e, t⟩ := ((W.embeds_wr T pos).soft (f := f) (fun x y => hf.rat ![x, y])).mpr h
  exact Binary.division (hf.wr T) (hd.amp_left _ k) e t

variable {F : Pattern G.Z} {f : c.Pose → Mor X X}

theorem Through.tensor_divide (hf : D.Through i j F f)
    {d : G.Z → G.Z → Mor T T}
    (hd : D.Has U d) (pos : 0 < W.size T) (e : U.Envelope F) :
    ∃ q, D.Background c q ∧
      (∀ x, q x ≫ₐ X ◁ₐ d (i.eval x) (j.eval x) = f x ▷ₐ T) ∧
      ∀ x, 0 < U (i.eval x / j.eval x) → q x = 0 := by
  obtain ⟨Y, Z, l, g, k, p, h, b, t, a⟩ := hf
  obtain ⟨q, hq, u⟩ := h.tensor_divide hd pos ⟨_, e, t⟩
  have q₁ : D.Background c (fun x => q (i.eval x) (j.eval x)) :=
    hq.subst (pair i j)
  refine ⟨_, (p.wr T).seq (q₁.seq (b.wr T)), fun x => ?_, fun x z => ?_⟩
  · rw [a, Mor.seq_assoc, Mor.seq_assoc, wr_seq_wl, ← wl_seq_wr (k x),
      ← Mor.seq_assoc (q _ _), u.seq, ← wr_seq, ← wr_seq]
  · rw [u.zero _ _ z, Mor.zero_seq, Mor.seq_zero]

namespace Rig

/-- Chart form: denominator on a disjoint row. -/
theorem through_divide (hf : D.Through i j F f)
    {d : G.Z → G.Z → Mor T T} (hd : D.Has U d)
    (t : r.Slot X) (u : r.Slot T) (ne : u.i ≠ t.i)
    (e : U.Envelope F) :
    ∃ q, (r.g.stage c).Pooled q ∧ ∀ x,
      Pays (u.put (d (i.eval x) (j.eval x))) (t.put (f x)) (q x) := by
  let w := t.word.pair u.word (t.disjoint u ne)
  obtain ⟨q, hq, a, b⟩ := hf.tensor_divide hd u.pos e
  refine ⟨_, ⟨_, (r.bg (Fin.pos i.leg) w).mpr hq⟩, fun x => ?_⟩
  have p (g : Mor X X) (k : Mor T T) :
      r.F.put w (g ⊗ₐ k) = t.put g * u.put k :=
    r.good.pair ..
  constructor
  · have h := congrArg (r.F.put w) (a x)
    rw [r.good.seq, p, p, show t.put (aid X) = 1 from r.good.aid _,
      show u.put (aid T) = 1 from r.good.aid _, one_mul, mul_one] at h
    exact h
  · rcases (U.nonneg (i.eval x / j.eval x)).eq_or_lt with z|z
    · exact .inr (r.off_unit (r.denom_put hd u) z.symm)
    · left; rw [b x z, r.good.toSound.zero]

omit [W.Laws] [D.Laws] [G.LambdaRules] [A.Top] [W.AmpPack] in
theorem read_pair (l : r.g.Plan (pair i j)) (g) (x) :
    r.g.read x (r.g.map l g) =
      r.m.move ((r.g.subst _).wireMove l) (r.g.op₂ g (i.eval x) (j.eval x)) := by
  rw [r.g.read_map, pair_act]

/-- A summand with the rectangular factor after any background operator
proves membership in the pulled-back graph ideal, if total acceptance
of commutator tests is known. -/
theorem through_mem [D.Workshop] [Pattern.CylRules G.K]
    (nz : a ≠ 0) (hf : ∃ F, a.Envelope F ∧ D.Through i j F f)
    (t : r.Slot X) (l : r.g.Plan (pair i j))
    {q} (hq : (r.g.stage c).Pooled q)
    (k : (r.g.stage c).Accepted (fun x => t.put (f x) * q x)) :
    ∃ z ∈ (r.g.graphIdeal ⊥ a).map (r.g.map l), ∀ x, r.g.read x z = t.put (f x) * q x := by
  obtain ⟨_, e, hf⟩ := hf
  obtain ⟨_, p₁, m, n⟩ := e.profile_between
  obtain ⟨_, p₂, m₂, n₂⟩ := n.profile_between
  obtain ⟨g⟩ := Workshop.gate (D := D) p₁ m₂.margin p₂ ((m.trans m₂).ne_zero nz)
  let s := (r.g.subst _).wireMove l
  obtain ⟨u, d, h, eq, tests⟩ := r.place_gate ⊥ g s {t.i}
  have mem := Ideal.mem_map_of_mem (r.g.map l) (r.mem.mpr ⟨_, m, tests⟩)
  have ne : s u.i ≠ t.i := fun e => h (Finset.mem_singleton.mpr e)
  obtain ⟨v, p, a⟩ := r.through_divide hf g.has t (u.move s) ne n₂
  have pay x : Pays (r.g.read x (r.g.map l d)) (t.put (f x) * q x) ((v * q) x) := by
    rw [read_pair, eq, u.move_put]
    exact (a x).right _
  obtain ⟨w, b⟩ := ((p.mul hq).seen
    (((r.g.stage c).seen (r.g.map l d)).accepted.of_two k
      (fun x _ => (pay x).commute))).chart
  refine ⟨_, Ideal.mul_mem_right w _ mem, fun x => ?_⟩
  rw [map_mul]
  change _ * (r.g.stage c).read x w = _
  rw [b]
  exact (pay x).mul

end Rig
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
