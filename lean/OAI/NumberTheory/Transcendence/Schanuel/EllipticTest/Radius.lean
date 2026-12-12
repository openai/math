module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Detection
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Twin
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.CayleyBasis
import OAI.NumberTheory.Transcendence.Schanuel.Growth.RootDistance
import OAI.NumberTheory.Transcendence.Schanuel.Register.ProductLaws
import OAI.NumberTheory.Transcendence.Schanuel.LengthTransfer.Radial
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Truncation

/-!
# Radial lengths of calibrated pairs

Translation by 2 has a Cayley matrix with off-diagonal entries `i` and `-i`.
Invariance under `i` gives the hypotheses of the radial comparison estimate.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTest

open Growth LimitState Register Return EllipticReturn Circuit Filter CAT
open scoped Alphabet Topology

section gate

variable {m : ℕ} {α : Type} [Finite α]

/-- Cayley translation gate on a pair. -/
private def swing (m : ℕ) (α : Type) [Finite α] :
    ComplexDigits m α × ComplexDigits m α ≃+ ComplexDigits m α × ComplexDigits m α :=
  (ComplexDigits.binary ..).symm.trans
    ((rotorAdd _ _ (cayley M)).trans (ComplexDigits.binary ..))

private abbrev ji (x : ComplexDigits m α) := ComplexDigits.slotG _ _ gI x

private lemma swing_apply (x y : ComplexDigits m α) :
    swing m α (x, y) = (x - ji x + ji y, -ji x + (y + ji y)) := by
  rw [swing, AddEquiv.trans_apply, AddEquiv.trans_apply, rotorAdd_apply, rotorAct_binary,
    AddEquiv.apply_symm_apply, cayley_M]
  simp [ji]

omit [Finite α] in
private lemma ji_twice (x : ComplexDigits m α) : ji (ji x) = -x := by
  simp [ji, ← ComplexDigits.slotG_mul, show gI * gI = -1 by decide]

private lemma swing_left (x : ComplexDigits m α) :
    swing m α (ji x, 0) + (-x + -ji x, 0) = (0, x) := by
  have h : ji (0 : ComplexDigits m α) = 0 := map_zero _
  rw [swing_apply, ji_twice, h]
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel

private lemma swing_right (x : ComplexDigits m α) :
    swing m α (0, -ji x) + (0, -x + ji x) = (x, 0) := by
  have h : ji (0 : ComplexDigits m α) = 0 := map_zero _
  have hm : ji (-ji x) = -ji (ji x) := map_neg _ _
  rw [swing_apply, hm, ji_twice, h]
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel

private lemma spin_swing {A : StateSpace} (x y : A (ComplexDigits m α)) {r : ℝ}
    (h : LengthTransfer.TangentBound (A.anchor _ 1)
      (run (ComplexDigits.binary ..).symm.toEquiv (x ⊠ y)) (rotorAct _ _ (cayley M)) r) :
    LengthTransfer.TangentBound (A.anchor _ 1) (x ⊠ y) (swing m α).toEquiv r := by
  let e : ComplexDigits m (α ⊕ α) ⇝ ComplexDigits m α × ComplexDigits m α := (ComplexDigits.binary ..).toEquiv
  have he : e ⨟ (swing m α).toEquiv = rotorAct _ _ (cayley M) ⨟ e := by
    apply Equiv.ext
    intro z
    change swing m α (ComplexDigits.binary _ _ _ z) = _
    rw [swing, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
    rfl
  rw [← run_inv' e (x ⊠ y), ← A.run_anchor e 1]
  exact h.run e he

end gate

private lemma liquid {A : StateSpace} [A.Buffered] {X : Type} [Alphabet X] [AddCommGroup X]
    {x : A X} {l u : ℝ} (hx : StateSpace.Caps l u x) :
    VanishingTail x (A.anchor _ 1) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ s, s * tailNorm x (A.anchor _ 1) s ≤ C := ⟨_, hx.tailNorm_anchor 1⟩
  refine liquid_of_exists fun ε he => ?_
  obtain ⟨s, hs⟩ := exists_gt (max 0 (C / ε))
  exact ⟨s, le_of_mul_le_mul_left ((hC s).trans
    ((div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hs)).le) ((le_max_left _ _).trans_lt hs)⟩

variable {ι : Type} {B : ScaledFamily ι} [StateSpace.Facts]
variable {n : ι → ℕ} {α : Type} [Finite α]

private lemma radial (x : Register B n α)
    (h : ∃ c : ℝ, sq (anchor _ _ 1) x ≤ algebraMap ℝ _ c) :
    ∃ u : ℝ, sq (anchor _ _ 1) x = algebraMap ℝ _ (u^2) ∧
      Tendsto (fun i => √(B.weight i) * dist ((B.arena i).anchor _ 1) (x.rep i)) B.U (𝓝 u) := by
  have he := distRoot_real_of_sq h.choose_spec
  rw [← (StateFamily.represents_anchor ..).distRoot_eq x.represents] at he
  refine ⟨_, ?_, B.root.eval_tendsto_iff.mp he.symm⟩
  rw [← (StateFamily.represents_anchor ..).sq_eq x.represents]
  exact B.eval_sq_eq_of_root he.symm

variable [∀ i, (B.arena i).Buffered] {P : BaseFam B} {x y : Register B n α}

lemma TwinTest.gauge (h : TwinTest P (pair x y)) (hp : HasSpinner P (cayley M))
    (hx : ImaginaryInvariant x) (hy : ImaginaryInvariant y)
    (dx : ∃ c : ℝ, sq (anchor _ _ 1) x ≤ algebraMap ℝ _ c)
    (dy : ∃ c : ℝ, sq (anchor _ _ 1) y ≤ algebraMap ℝ _ c) :
    sq (anchor _ _ 1) x = sq (anchor _ _ 1) y := by
  let z : (loom B n α).At :=
    (x.rep.pack y.rep).run (fun _ => (ComplexDigits.binary ..).symm.toEquiv)
  have hz : z.Represents (pair x y) := represents_pair x.represents y.represents
  obtain ⟨_, _, hc⟩ := hz.live.bounded
  have hs := ((via hz).mp h).spin_free hp (hc.mono fun _ => liquid)

  obtain ⟨u, eu, hu⟩ := radial x dx
  obtain ⟨v, ev, hv⟩ := radial y dy
  suffices |u - v| ≤ 0 by
    rw [eu, ev, sub_eq_zero.mp (abs_nonpos_iff.mp this)]
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨r, hr, w, hw, heq⟩ := hs (ε / 6) (by positivity)
  have mx : Map (fun _ => ji) x x := hx
  have my : Map (fun _ => ji) y y := hy
  calc
    |u - v| ≤ 6 * w := LengthTransfer.radial_bound x.represents y.represents
      (hr.mono fun i => spin_swing (x.rep i) (y.rep i))
      (fun _ => swing_left) (fun _ => swing_right) mx ((map_neg_self x).add mx.neg)
      my.neg ((map_neg_self y).add my) hu hv (B.root.eval_tendsto_iff.mp heq)
    _ ≤ 0 + ε := by linarith

end OAI.NumberTheory.Transcendence.Schanuel.EllipticTest
