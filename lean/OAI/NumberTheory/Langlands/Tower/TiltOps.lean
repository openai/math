module

public import OAI.NumberTheory.Langlands.Tower.TiltFn
import OAI.NumberTheory.Langlands.Tilt.Promotion

/-!
# Analytic operations on tilt-valued functions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tower

variable {p : ℕ} [Fact p.Prime] {S : Set (Cp p)}

local notation "F" => Tilt p (Cp p)

namespace TiltFn

variable {T : Tower (Cp p) S} {f g : T.X → Tilt p (Cp p)}

theorem const (a : F) : T.TiltFn (fun _ => a) := fun _ => T.const_mem _

theorem congr (hf : T.TiltFn f) (h : ∀ x, f x = g x) : T.TiltFn g := funext h ▸ hf

theorem sharp (hf : T.TiltFn f) : (fun x => (f x).sharp) ∈ T.R := hf 0

theorem bdd (hf : T.TiltFn f) : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M := by
  simpa only [Tilt.norm_val_zero] using T.bdd (hf 0)

theorem continuous (hf : T.TiltFn f) : Continuous f :=
  Tilt.isEmbedding_val.isInducing.continuous_iff.mpr
    (continuous_pi fun n => (T.uc (hf n)).continuous)

theorem closed (hf : ∀ ε : ℝ, 0 < ε → ∃ g, T.TiltFn g ∧ ∀ x, ‖f x - g x‖ ≤ ε) :
    T.TiltFn f := by
  obtain ⟨h, hh, hfh⟩ := hf 1 zero_lt_one
  obtain ⟨M, hM⟩ := hh.bdd
  have hb (x) : ‖f x‖ ≤ 1 + M := (norm_le_norm_sub_add _ _).trans (add_le_add (hfh x) (hM x))
  intro n
  apply T.closed
  intro ε he
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (Tilt.uniformContinuousOn_val (p := p) (A := Cp p) (1 + (1 + M)) n) ε he
  obtain ⟨g, hg, hfg⟩ := hf (min 1 (δ/2)) (by positivity)
  refine ⟨_, hg n, fun x => ?_⟩
  have hgx : ‖g x‖ ≤ 1 + (1 + M) :=
    (norm_le_norm_sub_add _ _).trans (add_le_add
      ((norm_sub_rev _ _).le.trans ((hfg x).trans (min_le_left ..))) (hb x))
  rw [← dist_eq_norm]
  exact (hu (f x) ((hb x).trans (le_add_of_nonneg_left zero_le_one))
    (g x) hgx (by
      rw [dist_eq_norm]
      exact ((hfg x).trans (min_le_right ..)).trans_lt (half_lt_self hd))).le

theorem mul (hf : T.TiltFn f) (hg : T.TiltFn g) : T.TiltFn (fun x => f x * g x) := by
  intro n
  simp only [Tilt.val_mul]
  exact T.R.mul_mem (hf n) (hg n)

theorem neg (hf : T.TiltFn f) : T.TiltFn (fun x => -f x) :=
  ((const (-1)).mul hf).congr (fun _ => neg_one_mul _)

open Filter Topology in
theorem add (hf : T.TiltFn f) (hg : T.TiltFn g) : T.TiltFn (fun x => f x + g x) := by
  intro n
  obtain ⟨a, ha⟩ := T.bdd (hf n)
  obtain ⟨b, hb⟩ := T.bdd (hg n)
  apply T.closed
  intro ε he
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hl : Tendsto (fun k : ℕ => (p : ℝ)⁻¹^(k+1) * max a b) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)
    simpa only [Function.comp_def, zero_mul] using
      (h.comp (tendsto_add_atTop_nat 1)).mul_const (max a b)
  obtain ⟨k, hk⟩ := (hl.eventually (gt_mem_nhds he)).exists
  refine ⟨_, T.R.pow_mem (T.R.add_mem (hf (n+k)) (hg (n+k))) (p^k), fun x => ?_⟩
  exact (Tilt.norm_val_add_sub_pow_le (f x) (g x) n k).trans
    ((mul_le_mul_of_nonneg_left (max_le_max (ha x) (hb x)) (by positivity)).trans hk.le)

theorem sub (hf : T.TiltFn f) (hg : T.TiltFn g) : T.TiltFn (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pow (hf : T.TiltFn f) (k : ℕ) : T.TiltFn (fun x => f x ^ k) := by
  intro n
  simp only [Tilt.val_pow]
  exact T.R.pow_mem (hf n) k

theorem of_pow (k : ℕ) (hf : T.TiltFn (fun x => f x ^ p ^ k)) : T.TiltFn f := by
  intro n
  simpa only [Tilt.val_pow, Tilt.val_pow_p_pow] using hf (n+k)

open AG in
theorem frob (hf : T.TiltFn f) (k : ℤ) :
    T.TiltFn (fun x => (pfrobEquiv F p ^ k) (f x)) := by
  cases k with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, zpow_natCast, Witt.pfrobEquiv_pow_apply] using hf.pow (p^k)
  | negSucc k =>
    rw [zpow_negSucc]
    apply of_pow (k+1)
    refine hf.congr fun x => ?_
    rw [← Witt.pfrobEquiv_pow_apply]
    exact (RingEquiv.apply_symm_apply _ _).symm

end TiltFn

def tiltAlgebra (T : Tower (Cp p) S) : Subalgebra F (T.X → F) where
  carrier := {f | T.TiltFn f}
  algebraMap_mem' := TiltFn.const
  add_mem' := TiltFn.add
  mul_mem' := TiltFn.mul

theorem TiltFn.sum {T : Tower (Cp p) S} {ι : Type*} {s : Finset ι} {f : ι → T.X → F}
    (h : ∀ i ∈ s, T.TiltFn (f i)) : T.TiltFn (fun x => ∑ i ∈ s, f i x) := by
  have hs : T.TiltFn (∑ i ∈ s, f i) := T.tiltAlgebra.sum_mem h
  exact hs.congr fun _ => Finset.sum_apply ..

end OAI.NumberTheory.Langlands.Tower
