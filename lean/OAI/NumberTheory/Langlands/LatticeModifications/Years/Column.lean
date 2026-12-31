module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Forecast
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.LocalPay
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Chart
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology
import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Tax

/-!
# Through-cost payments with a bounded stand intercept
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Years

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter Crystal Glass
open scoped _root_.Topology

section
variable {ι σ α β γ : Type*} [Lattice α] [Ranked α] [OrderBot α]
  [Lattice β] [Ranked β] [OrderBot β]

structure Paid (K : Set (ι → ℝ)) (D : ScoreChart ι σ α) (E : ScoreChart ι σ β)
    (cost : (ι → ℝ) → ℝ) : Prop where
  pay : LocalPay K D E cost

variable {K K' : Set (ι → ℝ)}
  {D : ScoreChart ι σ α} {E : ScoreChart ι σ β} {c d : (ι → ℝ) → ℝ}

lemma Paid.refl (K : Set (ι → ℝ)) (D : ScoreChart ι σ α) : Paid K D D 0 :=
  ⟨LocalPay.refl _ _⟩

lemma Paid.restrict (p : Paid K D E c) (sub : K' ⊆ K) : Paid K' D E c :=
  ⟨LocalPay.restrict p.pay sub⟩

lemma Paid.trans [Lattice γ] [Ranked γ] [OrderBot γ] {G : ScoreChart ι σ γ}
    (p : Paid K D E c) (q : Paid K E G d) : Paid K D G (c + d) :=
  ⟨LocalPay.trans p.pay q.pay⟩
end

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

/-! We can append drums in any chosen slot. -/

lemma has_drum {A : Badges} (h : r.Valid U A) {k} (hk : k ∈ A.slots) :
    ∃ d : Drum S I, d.slot = k ∧ d.Valid r U A := by
  obtain ⟨f, hf⟩ := h.flight.fastest hk
  have hp : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.prop.one_lt)
  choose c rat st little using fun b =>
    S.clock.exists_short_strict ((y k).nodup b) hp
  refine ⟨⟨k, f, fun _ => default, c⟩, rfl, hf, ?_, st, ?_⟩
  · obtain ⟨k, hk⟩ := S.levels.exists_mem default
    exact ⟨k, Eventually.of_forall fun _ => hk⟩
  · intro b i j i' j'
    exact (sub_lt_self _ (little b ⟨_,j'⟩).1) |>.trans (little b ⟨_,j⟩).2

variable {v : Viewport U}

structure Backbeat (v : Viewport U) where
  speed : ℝ
  nonneg : 0 ≤ speed
  tends : Tendsto (fun i => (v.width i)⁻¹) U.f (𝓝 speed)

namespace Backbeat

lemma nonempty (h : ∃ d > (0 : ℝ), ∀ᶠ i in U.f, d ≤ v.width i) :
    Nonempty (Backbeat v) := by
  obtain ⟨d, hd, g⟩ := h
  have b : ∀ᶠ i in U.f, (v.width i)⁻¹ ∈ Set.Icc 0 d⁻¹ :=
    g.mono fun i hi => ⟨(inv_pos.mpr (v.width_pos i)).le, (inv_le_inv₀ (v.width_pos i) hd).mpr hi⟩
  obtain ⟨x, hx, t⟩ := (isCompact_Icc (a := 0) (b := d⁻¹)).ultrafilter_le_nhds'
    (U.ultra.map (fun i => (v.width i)⁻¹)) b
  exact ⟨⟨x, hx.1, t⟩⟩

variable {venue : I → Venue l y} (B : Backbeat v) (N : Stand venue Z)

def overhead : ℝ := ‖fun k => (N.atSlot k).base‖ * B.speed

def shift (k : Z) (i : S.clock.Osc) : ℝ := (N.atSlot k).base i * B.speed

lemma shift_tends (k : Z) (i : S.clock.Osc) :
    Tendsto (fun j => (N.atSlot k).base i / v.width j) U.f (𝓝 (B.shift N k i)) := by
  simp_rw [div_eq_mul_inv]
  exact B.tends.const_mul _

lemma shift_le (k : Z) (i : S.clock.Osc) : B.shift N k i ≤ B.overhead N :=
  mul_le_mul_of_nonneg_right (((le_abs_self _).trans (norm_le_pi_norm (N.atSlot k).base i)).trans
    (norm_le_pi_norm (fun k => (N.atSlot k).base) k)) B.nonneg

end Backbeat

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} [Serre.Available.{u}]
variable {X : Role U r} {b : Audio f C P v} {N : Stand r.v Z}

open Lucent

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma zone_small {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {z g} (h : CardZone 10 K z g) :
    Metric.closedBall z g ⊆ K :=
  (Metric.closedBall_subset_closedBall (by linarith [h.1] : g ≤ 10*g)).trans h.2

/-- Payments on adding one note. -/
structure Beat (X : Role U r) (b : Audio f C P v) (N : Stand r.v Z)
    (B : Backbeat v) (k : Z) : Prop where
  slot : X.d.slot ∈ X.A.slots
  tidy (t) : Tidy (wing N.cone) X.factor ((X.loop t).board b N)
  free (n : X.d.Note X.A) (t) :
    Paid N.cone ((X.loop t).board b N) ((X.loop (n::t)).board b N) 0
  axial (i : S.clock.Osc) {z g} : CardZone 10 N.cone z g →
    ∃ n : X.d.Note X.A, ∃ cap > (0 : ℝ), ∀ ℓ ∈ Set.Icc 0 cap, ∀ t,
      Paid (Metric.closedBall z g) ((X.loop t).board b N) ((X.loop (n::t)).board b N)
        (fun y => ℓ * (B.shift N k i + y (k,i)))

namespace Beat

variable {B : Backbeat v} {k : Z} (p : Beat X b N B k)

def tape (p : Beat X b N B k) : ℕ → X.d.Tape X.A
  | 0 => X.t
  | n+1 => ⟨true,p.slot⟩ :: ⟨false,p.slot⟩ :: tape p n

lemma grows {m n : ℕ} (h : m ≤ n) :
    Paid N.cone ((X.loop (p.tape m)).board b N) ((X.loop (p.tape n)).board b N) 0 := by
  induction n, h using Nat.le_induction with
  | base => exact Paid.refl ..
  | succ n _ ih =>
    have pay := (ih.trans (p.free ⟨false,p.slot⟩ _)).trans (p.free ⟨true,p.slot⟩ _)
    rw [add_zero, add_zero] at pay
    exact pay

private lemma single {z g} (zone : CardZone 10 N.cone z g) (i) :
    ∃ cap > (0 : ℝ), ∀ ℓ ∈ Set.Icc 0 cap, ∀ m,
      Paid (Metric.closedBall z g) ((X.loop (p.tape m)).board b N)
        ((X.loop (p.tape (m+1))).board b N)
        (fun y => ℓ * (B.shift N k i + y (k,i))) := by
  obtain ⟨⟨j,hj⟩, cap, hc, pay⟩ := p.axial i zone
  refine ⟨cap,hc,fun ℓ hl m => ?_⟩
  cases j with
  | false =>
    have q := (pay ℓ hl (p.tape m)).trans ((p.free ⟨true,hj⟩ _).restrict (zone_small zone))
    rw [add_zero] at q
    exact q
  | true =>
    have q := ((p.free ⟨false,hj⟩ (p.tape m)).restrict (zone_small zone)).trans (pay ℓ hl _)
    rw [zero_add] at q
    exact q

lemma adds {z g} (zone : CardZone 10 N.cone z g) (i) {a w : ℝ}
    (ha : 0 < a) (hw : a * B.overhead N ≤ w) (m : ℕ) :
    ∃ n, Paid (Metric.closedBall z g) ((X.loop (p.tape m)).board b N)
      ((X.loop (p.tape n)).board b N) (fun y => w + a * y (k,i)) := by
  obtain ⟨cap, hc, pay⟩ := p.single zone i
  obtain ⟨n, hn⟩ := exists_nat_gt (a/cap)
  have hn' := (div_pos ha hc).trans hn
  let t := w - a * B.shift N k i
  have ht : 0 ≤ t := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (B.shift_le ..) ha.le).trans hw)
  specialize pay (a/n) ⟨(div_pos ha hn').le,
    ((div_lt_iff₀ hn').mpr (by rw [mul_comm]; exact (div_lt_iff₀ hc).mp hn)).le⟩
  have chain (j : ℕ) : Paid (Metric.closedBall z g) ((X.loop (p.tape m)).board b N)
      ((X.loop (p.tape (m+j))).board b N)
      (fun y => t + j * (a/n) * (B.shift N k i + y (k,i))) := by
    induction j with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact Paid.restrict ⟨self_lower (p.tidy _) ht⟩ (fun _ h => N.goodCone.toWing (zone_small zone h))
    | succ j ih =>
      have q := ih.trans (pay _)
      simp only [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact q

  specialize chain n
  simp only [mul_div_cancel₀ _ hn'.ne', mul_add, t, ← add_assoc, sub_add_cancel] at chain
  exact ⟨_, chain⟩

end Beat

end OAI.NumberTheory.Langlands.LatticeModifications.Years
