module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Cleaning
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.BandApprox
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.SailBound
import OAI.NumberTheory.Langlands.Tower.TiltOps

/-!
# Clean a sail at the unit circle
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands

open FF Sen.CC Filter

variable {p : ℕ} [Fact p.Prime]

namespace Scene

variable {s : Stage} {J : ℕ} (R : Scene p s J)

def motion (x : R.drift.T.X) : Twist p :=
  ⟨_, R.iso x⟩

lemma small_motion (x : R.drift.T.X) :
    (R.motion x).Small (J*s.m-(s.m+1)) := by
  have hh := R.small x
  rw [Deep, ← Nat.cast_pow, pRad_nat, inv_pow] at hh
  exact hh

lemma edge_motion (hJ : 2 ≤ J) (hm : J ≤ s.m)
    {x : R.drift.T.X} {g : Gp p} (h : R.Good x g) :
    Edge (J*s.m-(s.m+1)) (R.motion x) g := by
  refine ⟨h.2.mono ?_,h.1.mono ?_⟩
  · rw [Nat.cast_sub (by nlinarith [s.m_pos])]
    push_cast
    linarith
  · unfold Stage.contact
    exact_mod_cast (show (J*s.m-(s.m+1))^4 ≤ s.m^8 from calc
      _ ≤ (s.m^2)^4 := Nat.pow_le_pow_left ((Nat.sub_le ..).trans (by nlinarith)) _
      _ = _ := by ring)

end Scene

variable [Theory] [WittData] {b : Band p} {w : Grade}

lemma clean_regular {S : Set (Cp p)} {T : Tower (Cp p) S}
    (ψ : T.X → Twist p) (ha : ∀ a, T.TiltFn (fun x => (ψ x).f a))
    (z : Fin w.h → Twist p → b.R) (hz : ∀ i, z i ∈ regular b)
    (H : ℝ)
    (h : ∀ x i, Deep p (b.phi (z i (ψ x)) -
      (p : b.S)^w.step i * b.res (z (w.next i) (ψ x))) H) :
    ∃ y, Digits T y ∧ ∀ x,
      Deep p (b.center (z 0 (ψ x)) - restrict .unit (liftInt (y x))) H := by
  choose v hv e using fun i => band_approx ψ ha (hz i) H
  have hc (x i) : Deep p (b.phi (onBand b (v i x)) -
      (p : b.S)^w.step i * b.res (onBand b (v (w.next i) x))) H := by
    have h1 : Deep p (b.phi (onBand b (v i x)) - b.phi (z i (ψ x))) H := by
      rw [← map_sub]
      exact (e i x).symm.of_norm_le (B.norm_phi_le ..)
    refine (h1.trans (h x i)).trans ?_
    rw [← mul_sub, ← map_sub]
    have hp : Deep p ((p : b.S)^w.step i) 0 := by
      rw [Deep, B.norm_circle, B.gauss_pow, B.gauss_p, ← pRad_nat, pRad_le_pRad]
      positivity
    exact hp.mul_of_zero_left ((e _ x).of_norm_le (B.norm_res_le ..))
  choose y ey hy using fun x => clean_cycle _ (hc x)
  refine ⟨y,fun i => ?_, fun x => ?_⟩
  · simp only [ey]
    by_cases hi : (i : ℝ) < H
    · simp only [ite_eq_left hi]
      exact hv _ _
    · simp only [ite_eq_right hi]
      exact Tower.TiltFn.const _
  · refine Deep.trans ?_ (hy x)
    rw [← map_sub]
    exact (e _ x).of_norm_le (B.norm_res_le ..)

public theorem cleaning : Cleaning p := by
  intro b w N f hf K J hJ
  obtain ⟨z,hz,C,hC,h⟩ := hf.lift
  obtain ⟨d,hd⟩ := exists_pRad_eq p hC
  obtain ⟨a,ha⟩ := regular_bound (hz 0)
  obtain ⟨v,hv⟩ := eventually_atTop.mp h
  let c := min a (d-(N+1))
  refine ⟨c,?_⟩
  filter_upwards [(large_top K).eventually (eventually_ge_atTop J),
    (large_top K).eventually (eventually_ge_atTop (v+1))]
    with s hm hm' R
  let H := (N+1)*(J-1)*s.m+c
  have hc : c ≤ H := le_add_of_nonneg_left (by
    have : 0 ≤ (J : ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast Nat.one_le_of_lt hJ)
    positivity)
  specialize hv (J*s.m-(s.m+1))
    (Nat.le_sub_of_add_le (by nlinarith))
  have hbound : C * pRad p ((J*s.m-(s.m+1) : ℕ) : ℝ) ^ (N+1) ≤ pRad p H := by
    rw [← hd, ← Real.rpow_natCast (pRad _ _), ← pRad_mul, ← pRad_add, pRad_le_pRad,
      Nat.cast_sub (by nlinarith : s.m+1 ≤ J*s.m)]
    unfold H
    push_cast
    linarith [show c ≤ d-(N+1) from min_le_right ..]
  obtain ⟨y,hy,e⟩ := clean_regular R.motion R.analytic z hz H
    (fun x i => ((hv _ (R.small_motion x)).1 i).trans hbound)
  refine ⟨y,hy,fun x => ?_,fun x g hg => ?_⟩
  · have h0 : Deep p (b.center (z 0 (R.motion x))) c :=
      ((ha _).mono (min_le_left ..)).of_norm_le (B.norm_res_le ..)
    rw [G_one_iff]
    simpa only [sub_add_cancel] using ((e x).symm.mono hc).add h0
  · rw [G_one_iff, map_sub]
    exact (e x).symm.trans
      (((hv _ (R.small_motion x)).2 g (R.edge_motion hJ hm hg)).trans hbound)

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
