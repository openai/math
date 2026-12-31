module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PowerAPI
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
public import OAI.NumberTheory.Langlands.LawEnvelope
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel.Operation
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel.Score
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Splice
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Proof of the power theorem

Use splicing and the component calibration in each engine, then
saturation to keep scores low on all asks after acceleration.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel

open scoped Ac
open DG _root_.CategoryTheory Filter Topology BUP

variable {I : Type} {U : UFrame I} {A : I → Ac.{0}}
  [∀ i, Tensor (A i)] [∀ i, Abel (A i)] [∀ i, Measured (A i)]
  [∀ i, TensorMeasured (A i)]
variable [Serre.Available.{0}]
variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] {K : BUP U C}
  {s : Format} {b : Base (U.ranked A).cat}

variable {x : Station b s} {d : ∀ i, Device (A i) s (C i).triCat}
variable {a : Accel x K d} {ψ : ∀ i, (C i).triCat → ℝ}

local notation "P" => U.ranked A

variable [U.CI] [BUP.Law] [Law.EnvelopeAPI] {χ : b.cat → ℝ}

public theorem power (h : a.Wired)
    (spark : ∀ i, Spark (d i).action (d i).price (ψ i))
    (recv : a.Receives χ ψ) : Powered (stepBank U A) x χ := by
  classical
  obtain ⟨θ,r⟩ := h.realizes
  have fired (i) : Engine.Fired (θ i) (ψ i) :=
    (h.engines i).fired (h.current i).join
      (hasSplicing (h.current i).attain (h.current i).couples) (spark i) (θ i)
  let X (i) := {f // Engine.Fuse.Sound f (θ i) (ψ i)}
  have ne (i) : Nonempty (X i) := by
    obtain ⟨f,hf,-⟩ := fired i (ι := Empty) (v := Empty.elim) (U := (fun j => j.elim))
      (r := Empty.elim) (fun j => j.elim) zero_lt_one
    exact ⟨⟨f,hf⟩⟩
  intro Q count
  have := count.to_subtype
  choose w eq using fun q : Q => (P).sub_surjective _ q.val.mask
  let δ (n : ℕ) : ℝ := 1 / (n + 1)
  have pos n : 0 < δ n := by unfold δ; positivity
  let OK i (j : Q × ℕ) (f : X i) :=
    f.1.score (w j.1 i) ≤ 2 * j.1.val.error + 3 * δ j.2
  have finite (J : Finset (Q × ℕ)) :
      ∀ᶠ i in U.f, ∃ f, ∀ j ∈ J, OK i j f := by
    let n := J.sup Prod.snd
    let cost (j : Q × ℕ) := j.1.val.error + δ n
    have works : ∀ᶠ i in U.f, ∀ j : J, RectApprox (w j.val.1 i) (cost j) :=
      eventually_all.mpr fun j =>
        j.val.1.val.credit _ (eq _) _ (lt_add_of_pos_right _ (pos n))
    filter_upwards [works] with i hi
    obtain ⟨f,hf,sc⟩ := fired i hi (pos n)
    refine ⟨⟨f, hf⟩, fun j hj => (sc ⟨j,hj⟩).trans ?_⟩
    have le : j.2 ≤ n := Finset.le_sup (f := Prod.snd) hj
    have d : δ n ≤ δ j.2 := one_div_le_one_div_of_le (by positivity) (by gcongr)
    change 2 * (j.1.val.error + δ n) + δ n ≤ _
    linarith
  obtain ⟨f,good⟩ := U.saturation finite
  let c : Circuit a ψ := ⟨θ, (fun i => (f i).1), h.good, r, fun i => (f i).2⟩
  obtain ⟨l⟩ := c.live
  refine ⟨l.run, l.sound recv, fun a' ha => ?_⟩
  let q : Q := ⟨a',ha⟩
  change l.run.score q.val.mask ≤ _
  rw [← eq q]
  have lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lim' := (lim.const_mul 3).const_add (2 * a'.error)
  rw [mul_zero, add_zero] at lim'
  exact ge_of_tendsto' lim' fun n =>
    le_of_tendsto (l.score _ (w q)) (good (q,n))

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

public theorem powerAPI [Serre.Available.{0}] [BUP.Law] [Law.EnvelopeAPI] : PowerAPI :=
  ⟨Accel.power⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
