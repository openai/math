module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Kernel

/-!
# Approximate gluing for moving kernels
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Kernel

open Analysis.Langlands ArithmeticGeometry.Langlands

open FF Sen.CC Finset Filter
open scoped MNA

lemma remainder_bound {S d ι U : Type}
    [NormedCommRing S] [NormOneClass S] [IsUltrametricDist S]
    [Fintype d] [DecidableEq d] [Finite ι]
    (N : ℕ) (r : ℕ → ℝ) (hr : ∀ v, 0 ≤ r v)
    (P : ℕ → U → Prop) (X : U → S)
    (A : ι → ℕ → Matrix d d S) (E : U → ℕ → Matrix d d S)
    (hx : ∃ D : ℝ, 0 < D ∧ ∀ᶠ v in atTop, ∀ u, P v u → ‖X u‖ ≤ D * r v)
    (he : ∀ m, ∃ C : ℝ, 0 < C ∧ ∀ᶠ v in atTop, ∀ u, P v u → ‖E u m‖ ≤ C * r v ^ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v in atTop, ∀ u, P v u → ∀ i,
      ‖∑ k ∈ range (N+1), X u ^ k • (A i k * E u (N+1-k))‖ ≤ C * r v ^ (N+1) := by
  obtain ⟨D,hD,hx⟩ := hx
  choose C hC he using he
  obtain ⟨B,hB⟩ := (Set.finite_range
    (fun ik : ι × Fin (N+1) => D ^ ik.2.val * (‖A ik.1 ik.2‖ * C (N+1-ik.2)))).exists_le
  have hb : 0 < max B 1 := lt_max_of_lt_right zero_lt_one
  refine ⟨max B 1, hb, ?_⟩
  filter_upwards [hx,
    eventually_all.mpr (fun k : Fin (N+1) => he (N+1-k))]
    with v hxv hev u hP i
  have hv := hr v
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro k hk
  rw [mem_range] at hk
  calc
    _ ≤ (D * r v) ^ k * (‖A i k‖ * (C (N+1-k) * r v ^ (N+1-k))) := by
      refine (norm_smul_le ..).trans
        (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
      · exact (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (hxv u hP) k)
      · exact (norm_mul_le ..).trans
          (mul_le_mul_of_nonneg_left (hev ⟨k,hk⟩ u hP) (norm_nonneg _))
    _ = (D ^ k * (‖A i k‖ * C (N+1-k))) * r v ^ (N+1) := by
      rw [mul_pow, show r v ^ (N+1) = r v ^ k * r v ^ (N+1-k) by
        rw [← pow_add, Nat.add_sub_of_le hk.le]]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((hB _ ⟨(i,⟨k,hk⟩),rfl⟩).trans (le_max_left ..)) (by positivity)

variable [Theory] {p : ℕ} [Fact p.Prime] {b : Band p}
  {d : Type} [Fintype d] [DecidableEq d]
  {F : Frame b d} {w : Grade} {N : ℕ} (K : Kernel F w N)
  {ρ : Gp p →* Matrix d d ℚ_[p]} (hm : Matching ρ F)

lemma eig_phi {x : Plus p} (hx : Eig w x) (i : Fin w.h) :
    b.phi (sheet b.I i x) = p ^ w.step i * b.res (sheet b.I (w.next i) x) := by
  have e (y : Plus p) : b.phi (restrict b.I y) = restrict b.J (twist 1 y) := by
    rw [twist_one, Band.phi, restrict, restrict, B.phi_res]
    exact (B.res_phi y).symm
  simp only [sheet, AlgHom.coe_comp, Function.comp_apply]
  rw [e, ← twist_add, add_comm, Band.res, restrict, restrict, B.res_res]
  unfold Grade.step Grade.next
  split
  · rw [pow_zero, one_mul]
  · rw [show i.val + 1 = w.h by omega, hx, map_mul, map_pow, map_natCast,
      Fin.val_zero, twist_zero]

lemma H_phi (i : Fin w.h) (k : ℕ) :
    b.phi.mapMatrix (K.H i k) =
      (p : b.S) ^ w.step i • b.res.mapMatrix (K.H (w.next i) k) :=
  Matrix.ext fun a j => eig_phi (K.eig _ a j) _

section Glue

variable [Theta] [TLaws] (hb : Boundary b)
include hb

lemma delta (ψ : Twist p) :
    b.phi (ψ.delta b.I) = ψ.z b * b.phi (t p (Cp p) b.I) ∧
    b.res (ψ.delta b.I) = ψ.z b * b.res (t p (Cp p) b.I) := by
  have e : ψ.z b * t p (Cp p) b.J = ψ.delta b.J := by
    rw [Twist.z, mul_assoc, Ring.inverse_mul_cancel _ hb.unit, mul_one]
  constructor
  · rw [Band.phi, Twist.delta, map_sub, Twist.map, ← B.map_phi, phi_t, map_smul,
      mul_smul_comm, e, ← smul_sub]
    rfl
  · rw [Band.res, Twist.delta, map_sub, Twist.map, ← B.map_res, res_t, e]
    rfl

include hm

lemma glue :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v : ℕ in atTop, ∀ ψ : Twist p, ψ.Small v → ∀ i,
      ‖b.phi.mapMatrix (K.z i ψ) -
        (p : b.S)^w.step i • b.res.mapMatrix (K.z (w.next i) ψ)‖ ≤
        C * pRad p v ^ (N+1) := by
  let E (ψ : Twist p) (m : ℕ) :=
    ∑ j ∈ range m, ψ.z b ^ j •
      (b.phi.mapMatrix (F.transport ψ j) - b.res.mapMatrix (F.transport ψ j))
  have e (v : ℕ) : pRad p v = ((p : ℝ) ^ v)⁻¹ := by
    rw [pRad, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]
  obtain ⟨C,hC,h⟩ := remainder_bound N (fun v => pRad p v) (fun _ => pRad_nonneg ..)
    (fun v ψ => ψ.Small v) (fun ψ : Twist p => ψ.z b)
    (fun i k => b.phi.mapMatrix (K.H i k)) E
    (by
      obtain ⟨D,hD,h⟩ := hb.bound
      refine ⟨D,hD,?_⟩
      filter_upwards [h] with v hv ψ hψ
      rw [e]
      exact (hv ψ hψ).2)
    (fun m => by simp_rw [e]; exact hm.twist m)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with v hv ψ hψ i
  refine le_trans (le_of_eq (congrArg norm ?_)) (hv ψ hψ i)
  obtain ⟨e₁,e₂⟩ := delta hb ψ
  rw [K.specialize _ _ _ _ e₁, K.specialize _ _ _ _ e₂, smul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [smul_comm ((p : b.S) ^ _), ← smul_sub, ← smul_mul_assoc, ← K.H_phi, ← mul_sub]
  simp only [E, smul_sub, sum_sub_distrib]

end Glue

local notation "ι" => algebraMap ℚ_[p] b.R

lemma center_formula (g : Gp p) :
    K.z 0 (pureTwist g) - (restrict b.I).mapMatrix (K.target ρ g) =
      ∑ k ∈ range (N+1), ι (param g) ^ k • (K.H 0 k *
        ((∑ j ∈ range (N+1-k), param g ^ j • F.transport (pureTwist g) j) -
        (ρ g).map ι)) := by
  have e := K.specialize 0 (AlgHom.id ..) (pureTwist g) (ι (param g))
    (by rw [pure_t, Algebra.smul_def]; rfl)
  change K.z 0 (pureTwist g) = ∑ k ∈ range (N+1), ι (param g) ^ k • (K.H 0 k *
    ∑ j ∈ range (N+1-k), ι (param g) ^ j • F.transport (pureTwist g) j) at e
  have eρ : (restrict b.I).mapMatrix ((ρ g).map (algebraMap _ _)) = (ρ g).map ι :=
    Matrix.ext fun a j => (restrict b.I).commutes _
  rw [e, target, map_mul, eρ, map_sum, sum_mul, ← sum_sub_distrib]
  simp only [← map_pow, algebraMap_smul]
  apply sum_congr rfl
  intro k _
  rw [map_smul, smul_mul_assoc, ← smul_sub, mul_sub]
  rfl

include hm

lemma align :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v : ℕ in atTop, ∀ g, Deep p (param g) v →
      ‖K.z 0 (pureTwist g) - (restrict b.I).mapMatrix (K.target ρ g)‖ ≤
        C * pRad p v ^ (N+1) := by
  obtain ⟨C,hC,h⟩ := remainder_bound N (fun v => pRad p v) (fun _ => pRad_nonneg ..)
    (fun v g => Deep p (param g) v) (fun g => ι (param g)) K.H
    (fun g m => (∑ j ∈ range m, param g ^ j • F.transport (pureTwist g) j) - (ρ g).map ι)
    ⟨1,zero_lt_one,Eventually.of_forall fun v g hg => by simpa [Deep] using hg⟩ (galois_error hm)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with v hv g hg
  rw [K.center_formula]
  exact hv g hg 0

public theorem sail [Theta] [TLaws] [Adic.AxTransport] (hb : Boundary b)
    (hc : Continuous ρ) (hi : ∀ g, ‖ρ g‖ ≤ 1) (a j : d) :
    Sail b w N (fun g => K.target ρ g a j) := by
  obtain ⟨C,hC,h⟩ := K.glue hm hb
  obtain ⟨D,hD,k⟩ := K.align hm
  have hz (i) := K.contact i hm hc hi a j
  refine ⟨fun g => K.eig_target g a j, (fun i ψ => K.z i ψ a j), fun i => (hz i).mem,
    C+D+1, by positivity, ?_⟩
  filter_upwards [h, k, (hz 0).close (N+1)] with v hv kv ev ψ hψ
  have hr := pow_nonneg (pRad_nonneg p v) (N+1)
  constructor
  · intro i
    have hh := hv ψ hψ i
    exact ((MNA.entry_le _ a j).trans hh).trans
      (mul_le_mul_of_nonneg_right (by linarith) hr)
  · intro g he
    have e := ev ψ g he
    rw [map_sub, Deep, pRad, mul_comm, neg_mul_eq_neg_mul, Real.rpow_mul_natCast
      (Nat.cast_nonneg _)] at e
    have e' : ‖b.center (K.z 0 (pureTwist g) a j) -
        restrict .unit (K.target ρ g a j)‖ ≤ D * pRad p v ^ (N+1) := by
      have f : restrict .unit (K.target ρ g a j) =
          b.center (restrict b.I (K.target ρ g a j)) := (B.res_res _).symm
      rw [f, ← map_sub]
      exact (B.norm_res_le ..).trans ((MNA.entry_le _ a j).trans (kv g he.1))
    calc
      _ ≤ pRad p v ^ (N+1) + D * pRad p v ^ (N+1) :=
        (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add e e')
      _ ≤ _ := by linarith [mul_nonneg hC.le hr]

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Kernel
