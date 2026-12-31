module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.ArrayHull
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Stock

/-!
# Ramp budget by box packing

A ramp's job pole literally consists of an array of jobs from the
block stands. Assemble the array hull from such box estimates, hence
budget and radio.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall Scene Campaign Trial Sampling _root_.Topology
attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

variable {s : w.Face} {a : Trial w}

namespace Boxing

open Capsule

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  [Serre.Available.{0}] {f : Fleet R p} (box : Boxing w f) (hf : f.Rigorous)
  (M : Ramp a) (c : w.Claim s) (d : ℝ) (hd : 0 < d)

include box hf hd

lemma pole :
    ∃ p, (∀ h, Set.Countable (p h)) ∧
      ∀ (x : Audition a f) (hx : x.Tuneful),
        Hull x.capsule hx.valid a.viewport (M.zone c d) (w.shape s).dim
          (w.sigma * c.foot.area / d ^ (w.shape s).dim) p := by
  let n b := ((w.rise b).shape (s b)).dim
  let r b := (a.r b).s0.sigma (w.badges b) * (M.stand c b).area / d ^ n b
  have dim : (w.shape s).dim = ∑ b, n b := w.dim _
  have rate : (∏ b, r b) = w.sigma * c.foot.area / d ^ (w.shape s).dim := by
    unfold r
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, M.area, dim, Finset.prod_pow_eq_pow_sum]
    rfl
  have zone : M.zone c d = lists (M.batch c d) .univ := by ext; simp [lists, Ramp.zone]
  rw [zone, ← rate, dim]
  apply arrayHull hf (M.batch c d) n r _ .univ
  intro b
  have hull := box.blockHull hf (M.stand c b) (M.good c b) (M.staffed c b)
    ((M.stand c b).goodCone.wing_smul hd (M.wing c b))
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.prod_const,
    Finset.card_univ, card_pegboard (w.views s b) (w.sees s b)] at hull
  exact hull

lemma probe (h : ℝ) :
    ∃ tests : Set (Set a.Point),
      tests.Countable ∧
      (∀ t ∈ tests, t ⊆ M.zone c d) ∧
      ∀ (x : Audition a f) (hx : x.Tuneful), (x.book hx).Broadcasts (M.zone c d) h tests := by
  rcases le_or_gt h 0 with h0 | hp
  · exact ⟨∅, Set.countable_empty, by simp, fun _ _ =>
      ⟨by simp, fun _ _ => OrderSheet.clear_free h0⟩⟩
  obtain ⟨p, count, hull⟩ := box.pole hf M c d hd
  refine ⟨cutList (M.zone c d) '' p h, (count h).image _, ?_, fun x hx => ?_⟩
  · rintro _ ⟨_, _, rfl⟩
    exact fun _ hz => hz.1
  · obtain ⟨_, sold, _, chime⟩ := hull x hx h
    exact (chime hp).broadcasts sold.covers

omit box hf [GenericKit] [VelocityKit] [Serre.Available] in
private lemma cap_le {h} (hh : 0 ≤ h) :
    cap (w.shape s).dim (w.sigma * c.foot.area / d ^ (w.shape s).dim) h ≤
      w.factor s * (h / d) ^ (w.shape s).dim * c.foot.area := by
  unfold cap
  split
  · exact mul_nonneg (mul_nonneg (w.factor_pos _).le
      (pow_nonneg (div_nonneg hh hd.le) _)) c.foot.area_nonneg
  · apply le_of_eq
    rw [Piece.factor, div_pow]
    ring

omit hd in
lemma bank (x : Audition a f) (hx : x.Tuneful) (T : w.Sampler s) :
    (M.wharf s (x.book hx).surface).Bankable (pier T) Poster.area (w.shape s).dim (w.factor s) := by
  have := a.ci
  have fund := fundCriterion (Snapshot.completeThrough _) (x.book hx)
  refine ⟨(w.factor_pos _).le, fund.1, fund.2 _, ?_, ?_⟩
  · intro c _ d hd h
    obtain ⟨_, _, hull⟩ := box.pole hf M c d hd
    obtain ⟨_, sold, _⟩ := hull x hx h
    exact sold.env.symm ▸ sold
  · intro c _ d hd h hh
    obtain ⟨_, _, hull⟩ := box.pole hf M c d hd
    obtain ⟨_, sold, paid, _⟩ := hull x hx h
    exact sold.env.symm ▸ paid.mono (cap_le c d hd hh)

omit hd in
lemma provision (a : Trial w) :
    ∃ τ : Antenna a, ∀ (x : Audition a f) (hx : x.Tuneful), Stock τ (x.book hx) := by
  choose t cnt sub r using fun (M : Ramp a) (s : w.Face) (c : w.Claim s) => box.probe hf M c
  refine ⟨⟨fun M {s} => t M s, fun M {s} => cnt M s, fun M {s} => sub M s⟩, fun x hx =>
    ⟨fun M _ => box.bank hf M x hx, fun _ _ _ _ _ _ => r _ _ _ _ _ _ x hx⟩⟩

end Boxing
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
