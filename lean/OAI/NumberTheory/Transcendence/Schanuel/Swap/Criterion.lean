module

public import OAI.NumberTheory.Transcendence.Schanuel.Swap.Ideal
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.TangentTails
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Closure

/-!
# A sufficient condition for recovery

At each tolerance, `CanSwap` requires a single arithmetic operator that
works simultaneously for every phase and sampled state. `RecoveryCriterion`
asserts that this condition gives an admissible pair.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Swap
open CAT
open scoped unitInterval

open Circuit Presentation Filter Calibration Pairing

structure Lamp (X : Rack) where
  hi : Rack
  lo : Rack
  perm : Pairing.Perm (hi.prod lo) X
  temp : ℕ → ℝ

namespace Lamp

variable {X : Rack} (L : Lamp X) (p : Plan) (n : ℕ) (E : ThermalSystem (p.sky n))

/-- Data sampled in the macro index n, not packet-specific. -/
structure Valid : Prop where
  sized : p.Sized X
  dy_hi : ∀ᶠ n in p.U, (L.hi n).Dyadic
  dy_lo : ∀ᶠ n in p.U, (L.lo n).Dyadic
  small : ∃ C, ∀ᶠ n in p.U, 0 ≤ L.temp n ∧ L.temp n ≤ C * p.K n

def on : StateLimit E (X.post p n) :=
  StateLimit.pure E (bulb E _ (L.hi.post p n) (L.lo.post p n) (L.perm n) (L.temp n))

variable {p}

def family (f : SelectedScales p) (E : StateFamily f) : Family f E X :=
  fun i s _ => L.on p (f.n i) (E i s)

variable {L}

lemma Valid.sized_prod (h : L.Valid p) : p.Sized (L.hi.prod L.lo) :=
  h.sized.mono <| .of_forall fun n => .of_forall fun b =>
    (congrArg (Nat.cast : ℕ → ℝ) (Fintype.card_congr (L.perm n b))).le

lemma Valid.ready (h : L.Valid p) :
    ∀ᶠ n in p.U, (L.hi.post p n).Warm ∧ (L.lo.post p n).Warm ∧ 0 ≤ L.temp n := by
  obtain ⟨_, hs⟩ := h.small
  exact (h.sized_prod.fst.warm h.dy_hi).and
    ((h.sized_prod.snd.warm h.dy_lo).and (hs.mono fun _ a => a.1))

lemma Valid.bounded (h : L.Valid p) :
    ∃ C : ℝ, ∀ᶠ n in p.U, ∀ E, dist (L.on p n E) (StateLimit.cold E _) ≤ C := by
  obtain ⟨K, hs⟩ := h.small
  obtain ⟨M, hm⟩ := h.sized_prod.fst.rate_bound
  refine ⟨√(M * (K^2 / 2)), ?_⟩
  filter_upwards [h.ready, hs, hm] with n r t b E
  rw [dist_comm, on, StateLimit.cold, StateLimit.dist_pure,
    dist_cold_bulb _ _ _ _ _ r.1 t.1]
  have hrate := r.1.nonneg
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.1 t.2 _)
    (div_nonneg hrate (by norm_num : (0:ℝ) ≤ 2))).trans
  linear_combination K^2 / 2 * b.2

lemma Valid.fee (h : L.Valid p) :
    ∃ C : ℝ, ∀ᶠ n in p.U, ∀ (E : ThermalSystem (p.sky n)) [E.Buffered] s,
      s * tailNorm (StateLimit.cold E _) (L.on p n E) s ≤ C := by
  obtain ⟨M, hm⟩ := h.bounded
  refine ⟨100 * M^2, ?_⟩
  filter_upwards [h.ready, hm] with n r b E _ s
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dist_nonneg (b E) 2) (by norm_num))
  rw [dist_comm, on, StateLimit.cold, StateLimit.dist_pure, StateLimit.tailNorm_pure, bulb,
    ← E.run_cold (X := L.hi.post p n ◇ L.lo.post p n) (L.perm n),
    dist_run, tailNorm_run, ← E.pack_cold, dist_pack_right, tailNorm_pack_right, ← E.ghz_zero]
  exact ThermalSystem.Buffered.tailNorm_ghz r.1 le_rfl r.2.2 s

lemma Valid.admissiblePair (h : L.Valid p) {f : SelectedScales p} {w : Waist p}
    {E : StateFamily f} (H : ClosedPairs f w E) :
    H.admissiblePair X (L.family f E) := by
  have e : L.family f E =
      Family.perm L.perm ((Family.ghz f E L.hi (fun _ => 0) L.temp).pack (.cold f E L.lo)) := by
    funext i s θ
    rw [family, on, bulb, StateLimit.pure_run, StateLimit.pure_pack]
    rfl
  rw [e]
  refine H.perm _ (H.pack (H.ghz_small h.sized_prod.fst h.dy_hi _ _ ?_) (H.cold h.sized_prod.snd))
  obtain ⟨C,b⟩ := h.small
  exact ⟨C,b.mono fun _ t => ⟨neg_nonpos.mpr (t.1.trans t.2), t⟩⟩

end Lamp

variable {p : Plan}

/-- The geometric criterion for hatching. -/
structure CanSwap (f : SelectedScales p) (w : Waist p) (E : StateFamily f) (X : Rack)
    (L : Lamp X) (x : Family f E X) : Prop where
  valid : L.Valid p
  length : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f.V, ∀ s θ,
    dist (x i s θ) (StateLimit.cold (E i s) _) ^ 2 ≤
      dist (L.on p (f.n i) (E i s)) (StateLimit.cold (E i s) _) ^ 2 + ε
  swap : ∀ η : ℝ, 0 < η →
    ∃ (M : Rack) (d : Act f (M.prod (X.prod X)) (M.prod (X.prod X))),
      p.Sized M ∧ Drives f w (M.prod (X.prod X)) d ∧
      ∀ᶠ i in f.V, ∀ s θ,
        Ideal (M.post p (f.n i)) (X.post p (f.n i)) (d i s θ) ∧
        let z := StateLimit.cold (E i s) (M.post p (f.n i)) ⊠
          L.on p (f.n i) (E i s) ⊠ x i s θ
        dist (run (d i s θ) z) z ≤ η

class RecoveryCriterion : Prop where
  recover {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f}
    [∀ i s, (E i s).Buffered] {X : Rack} {L : Lamp X} {x : Family f E X}
    (h : CanSwap f w E X L x) (H : ClosedPairs f w E) : H.admissiblePair X x

lemma CanSwap.admissiblePair [RecoveryCriterion] {f : SelectedScales p} {w : Waist p} {E : StateFamily f}
    [∀ i s, (E i s).Buffered] {X : Rack} {L : Lamp X} {x : Family f E X}
    (h : CanSwap f w E X L x) (H : ClosedPairs f w E) : H.admissiblePair X x :=
  RecoveryCriterion.recover h H

end OAI.NumberTheory.Transcendence.Schanuel.Swap
