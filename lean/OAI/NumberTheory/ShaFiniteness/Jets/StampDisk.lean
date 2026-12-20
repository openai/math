module
public import OAI.NumberTheory.ShaFiniteness.Jets.Stamp
public import OAI.NumberTheory.ShaFiniteness.Jets.Cauchy
public import OAI.NumberTheory.ShaFiniteness.Jets.Based

/-!
## Fixed algebraic functions are bounded on suitable disks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC FF Filter Real

variable {E : Geo} {K : Amb} [NumberField K] {P : Pt}

namespace Stamp

variable (x : Stamp E)

def disk (P : Pt) : Disk E x.w :=
  ⟨P,(x.M^32)⁻¹, by mist only, by mist only⟩

@[simp] lemma radius : (x.disk P).r = (x.M^32)⁻¹ := rfl
@[simp] lemma center : (x.disk P).center = P := rfl

lemma tiny : (x.disk P).Tiny := by rw [Disk.Tiny,radius]; mist only

lemma smaller (n) [NeZero n] (Q) (h : Q ∈ (x.boost n).disk P) : Q ∈ x.disk P := by
  rw [Disk.mem_iff,radius,center,boost_M,boost_w] at h
  rw [Disk.mem_iff,radius,center]
  mist only [h,le_self_pow₀ x.one (NeZero.ne n)]

lemma param : (x.disk P).Holds (param E P) x.M :=
  x.tiny.param.mono (by rw [radius]; mist only)

private lemma kernel (D : Divisor)
    (h : ∀ Q ∈ D.support, 1 ≤ E.rho x.w (P-Q) * x.M)
    (Y) (hy : Y ∈ x.disk P) :
    D Y = 0 ∧
    |log (Divisor.green E x.w D Y)| ≤
      (∑ Q ∈ D.support, (D Q).natAbs : ℕ) * log (x.M ^ 4) := by
  rw [Disk.mem_iff,radius,center] at hy
  have hl Q (hq : Q ∈ D.support) : (x.M^4)⁻¹ ≤ E.delta x.w (Y-Q) := by
    have := h Q hq
    rw [show P-Q = Y-Q - (Y-P) by abel] at this
    mist only [this,hy]
  constructor
  · by_contra ne
    have := hl Y (Finsupp.mem_support_iff.mpr ne)
    rw [sub_self,E.delta_zero] at this
    mist only [this]
  rw [Divisor.green,log_exp,Divisor.extend_apply,Nat.cast_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun Q hq => ?_)
  beta_reduce
  rw [zsmul_eq_mul, abs_mul, show ((D Q).natAbs:ℝ) = |((D Q):ℝ)| by norm_cast; simp]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) (abs_nonneg _)
  · rw [← log_inv]
    exact log_le_log (by mist only) (hl Q hq)
  · exact log_le_log (by mist only [hl Q hq]) (by mist only)

end Stamp

namespace Postage

lemma unit {f : FF E} (hf : f.Based K) (hp : P ∈ Defined E K) (h : f.Jump P 0) :
    ∀ᶠ x in postage E, (x.disk P).Holds f x.M := by
  obtain ⟨D,hd⟩ := exists_div h.ne
  have hp0 := (hd P).unique h
  have alg' Q (hq : Q ∈ D.support) : Q ∈ Algebraic E := by
    apply algebraic_of_finite_orbit D.support.finite_toSet
    intro s hs
    have he : D (E.auto s Q) = D Q := by
      apply (hd _).unique
      rw [← hf s (fun _ hz => hs _ (le_alg K hz)), jump_galois]
      exact hd _
    exact Finsupp.mem_support_iff.mpr (by rw [he]; exact Finsupp.mem_support_iff.mp hq)
  have hr : ∀ᶠ x in postage E, ∀ Q ∈ D.support, 1 ≤ E.rho x.w (P-Q) * x.M := by
    rw [eventually_all_finset]; exact fun Q hq => rho
      (sub_mem (Defined.algebraic K hp) (alg' Q hq))
      (sub_ne_zero.mpr (by rintro rfl; exact Finsupp.mem_support_iff.mp hq hp0))
  apply boost (8*(∑ Q ∈ D.support, (D Q).natAbs)+1)
  filter_upwards [hr, scalar E (le_alg K (hf.eval hp))] with x hx heval
  refine ⟨fun hy => ?_, ?_⟩
  · exact ((hd _).congr (x.kernel D hx _ (x.smaller _ _ hy)).1).reg
  intro Y hy
  rw [Stamp.boost_w, Stamp.boost_M]
  obtain ⟨hy0,hY⟩ := x.kernel D hx Y (x.smaller _ _ hy)
  obtain ⟨c,hc,k⟩ := hd.green_eq x.w
  have hP := (x.kernel D hx P (x.disk P).mem).2
  rw [k P hp0] at heval
  rw [k Y hy0, ← log_le_log_iff (mul_pos hc (Divisor.green_pos ..)) (pow_pos x.pos _),
    log_mul hc.ne' (Divisor.green_pos ..).ne', log_pow]
  have hv := log_le_log (mul_pos hc (Divisor.green_pos ..)) heval
  rw [log_mul hc.ne' (Divisor.green_pos ..).ne'] at hv
  rw [abs_le, log_pow] at hP hY
  push_cast at hP hY ⊢
  linarith only [hv,hP.1,hY.2]

lemma chart {L : Chart E P} (h : L.Based K) :
    ∀ᶠ x in postage E, (x.disk P).half.Holds L.t x.M ∧
      (x.disk P).half.Price L (x.M^47) := by
  have b := Chart.based_std h.point
  have j := jump_param E P
  filter_upwards [unit (h.t.div b.t) h.point ((L.jump.div j).congr (sub_self _)),
    unit (b.t.div h.t) h.point ((j.div L.jump).congr (sub_self _))] with x hx hx'
  constructor
  · have q := hx.mul x.tiny.param
    rw [Chart.std_t, Stamp.center, div_mul_cancel₀ _ j.ne] at q
    exact (q.restrict (x.disk P).half_sub).mono (by rw [Stamp.radius]; mist only)
  · exact (x.tiny.half.price.change (hx'.restrict (x.disk P).half_sub)).mono
      (by rw [Disk.half_r,Stamp.radius]; mist only)

end Postage
end OAI.NumberTheory.ShaFiniteness.Jets
