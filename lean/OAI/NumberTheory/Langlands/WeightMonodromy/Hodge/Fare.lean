module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.SkinPages
public import OAI.NumberTheory.Langlands.SparseDefs
import OAI.NumberTheory.Langlands.Traffic
import OAI.NumberTheory.Langlands.Nesting

/-!
# The fare for crossing an incidence edge

Apply matching to produce a sparse-traffic approximation yielding
near nesting. Quantitative pairing bound proportional to the length
assigned to an edge.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open Combinatorics.Langlands

open Function

namespace Blocks

section
variable {Ω A B : Type} [Finite Ω] [Nonempty Ω] [Finite B] [AddCommGroup B]

lemma traffic_bound {f g : Ω → B} (hf : Equip f) (hg : Equip g)
    {D : Set B} (h : ∀ x, f x - g x ∈ D) :
    hf.read.traffic hg.read ≤ logSize D := by
  rw [Reading.traffic_le_iff]
  intro x
  let r := hg.read
  let get : r.part.Label → B := Quotient.lift g (fun _ _ h => h)
  have hget : Injective get := by
    intro i j e
    obtain ⟨v, rfl⟩ := r.part.label_surjective i
    obtain ⟨w, rfl⟩ := r.part.label_surjective j
    exact Quotient.sound (show g v = g w from e)
  apply logSize_le_of_injOn (fun i => f x - get i)
  · rintro _ ⟨y, hxy, rfl⟩
    rw [show f x = f y from hxy]
    exact h y
  · exact fun _ _ _ _ e => hget (sub_right_inj.mp e)

lemma near {f : Ω → A} {g : Ω → B} (hf : Equip f) (hg : Equip g) {c : ℝ}
    (hd : Nat.card B ∣ Nat.card A)
    (hc : logSize (differences hf.read g) ≤ c) :
    ∃ t : Reading Ω, t ≤ hf.read ∧ hg.read.toll t ≤ 2 * c := by
  obtain ⟨k, hk, h⟩ := hf.exists_snap hg hd
  refine ⟨(hk.comp hf).read, fun _ _ e => congrArg k e, ?_⟩
  rw [two_mul]
  refine add_le_add ((traffic_bound hg _ ?_).trans hc) ((traffic_bound _ hg ?_).trans hc) <;>
    intro x <;> obtain ⟨y, e, e'⟩ := h (f x)
  · exact ⟨x, y, e.symm, by rw [e']; rfl⟩
  · exact ⟨y, x, e, by rw [e']; rfl⟩

end

end Blocks

@[expose] public def Stage.fare (s : Stage) (p : ℕ) (ε : ℝ) : ℝ :=
  √(200 * s.rate p * (1 + 2 * (ε * s.b)))

namespace Blocks

variable {p : ℕ} [Fact p.Prime] {B : Blocks p} {s : Stage} {ε : ℝ} {J : ℕ}
variable {S : Type*} [MetricSpace S] [Zero S] [CAT0Cone S]
variable {t : B.Skins s ε} {j : Fin B.r} {l : B.Low j}

lemma fare {m : ℝ} {K : Book (B.Tape s J) S} (hm : 0 ≤ m)
    (hK : K.Sparse) (hr : K.rate = m * s.rate p) (u : B.Y)
    {A : Type} [Finite A] [AddCommGroup A] {f : B.Tape s J → A}
    (hf : Equip f) (hd : Nat.card A ∣ Nat.card (l.cord t u J).Rest)
    (hc : logSize (differences (l.cord t u J).neg f) ≤ ε * s.b) :
    m * (-s.fare p ε) ≤ pairing (K (l.cord t u J).neg.negPoint) (K hf.read.point) := by
  have hs : dist (K (l.cord t u J).neg.negPoint) 0 ≤ √m := by
    rw [Real.le_sqrt dist_nonneg hm, K.dist_zero_sq, Ripcord.energy_neg, reelCost,
      hr, mul_assoc, Stage.rate]
    apply mul_le_of_le_one_right hm
    have hp := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1:ℝ) < p)
    rw [inv_mul_le_iff₀ (mul_pos (Nat.cast_pos.mpr s.b_pos) hp), mul_one]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s.xle) hp.le
  rw [mul_neg, neg_le]
  apply (neg_le_abs _).trans
  apply (hK.abs_pairing_of_nearly_le _ _
    (near (l.cord t u J).equipLeft hf hd hc)).trans
  apply (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)).trans
  rw [hr, mul_left_comm (200:ℝ), mul_assoc, Real.sqrt_mul hm,
    ← mul_assoc, Real.mul_self_sqrt hm]
  exact le_rfl

public lemma Skins.fitsHelper.pair {j'} {r : B.Helper j'}
    (e : t.fitsHelper l r)
    {m : ℝ} {K : Book (B.Tape s J) S} (hm : 0 ≤ m)
    (hK : K.Sparse) (hr : K.rate = m * s.rate p) (u v : B.Y) :
    m * (-s.fare p ε) ≤
      pairing (K (l.cord t u J).neg.negPoint) (K (r.cord t v J).pos.point) :=
  fare hm hK hr u (r.cord t v J).equip (l.helper_dvd t u) (e.cost u v J)

public lemma Skins.fitsMain.pair {a}
    (e : t.fitsMain l a)
    {m : ℝ} {K : Book (B.Tape s J) S} (hm : 0 ≤ m)
    (hK : K.Sparse) (hr : K.rate = m * s.rate p) (u : B.Y) :
    m * (-s.fare p ε) ≤
      pairing (K (l.cord t u J).neg.negPoint)
        (K ((equip_suffY t.y.pattern).read.comap (shear a)).point) := by
  let hf := (equip_suffY (J := J) (s := s) t.y.pattern).comp (Equip.equiv (shear a))
  rw [show (equip_suffY t.y.pattern).read.comap (shear a) = hf.read by ext; rfl]
  exact fare hm hK hr u hf (l.main_dvd t u) (e.cost u J)

end Blocks

open _root_.Filter
open scoped Topology

namespace Run
variable (p : ℕ) [Fact p.Prime] (r : Run)

public lemma price_divisor_top : Tendsto (fun i => (r.s i).b * Real.log p) r.u.f atTop :=
  (tendsto_natCast_atTop_atTop.comp r.b_top).atTop_mul_const
    (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt))

public lemma price_rate_zero : Tendsto (fun i => (r.s i).rate p) r.u.f (𝓝 0) :=
  (r.price_divisor_top p).inv_tendsto_atTop

public lemma tendsto_fare_zero {ε} (h : Tendsto ε r.u.f (𝓝 0)) :
    Tendsto (fun i => (r.s i).fare p (ε i)) r.u.f (𝓝 0) := by
  have g := (((r.price_rate_zero p).const_mul 200).add
    (h.const_mul (400 * (Real.log p)⁻¹))).sqrt
  simp only [mul_zero, add_zero, Real.sqrt_zero] at g
  apply g.congr'
  filter_upwards with i
  have hb : ((r.s i).b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (r.s i).b_pos.ne'
  rw [Stage.fare, Stage.rate, mul_inv_rev]
  congr 1
  field_simp
  ring

end Run
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
