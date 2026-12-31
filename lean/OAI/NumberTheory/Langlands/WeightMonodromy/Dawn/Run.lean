module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Beacon
public import OAI.NumberTheory.Langlands.Search.BandCredit.Band
import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Beacon.BeaconFlight
import OAI.NumberTheory.Langlands.Search.Clear
import OAI.NumberTheory.Langlands.Search.ScaleSmall

/-!
# One-axis search schedule

We take a double initial ultrafilter, so negative center locations can be
chosen arbitrarily far left *after* n, while still being formally
independent of scale choices. Fixed entropy lattice.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Dawn

open Search Filter Topology Real

/-- Iterates: choose scale, then n, then leftward positions. -/
def dawn : Setup (ℕ × ℕ) where
  U := UFrame.omega.prod UFrame.omega
  g := 0
  n := Prod.fst
  c := 1
  n_top := (UFrame.omega.prodFst UFrame.omega).tendsto.mono_right UFrame.omega_le_atTop
  c_pos := one_pos

lemma dawn_eventually {P : dawn.Ω → Prop} :
    (∀ᶠ w in dawn.W.f, P w) ↔
      ∀ᶠ j in (scales 1).f, ∀ᶠ n in UFrame.omega.f, ∀ᶠ k in UFrame.omega.f, P (j,n,k) :=
  Iff.rfl

/-- Small scales relative to N. -/
structure Active {n : ℕ} (p : Cfg 0 n) : Prop where
  c : p.c = 1
  small : p.s 0 ≤ N n

lemma Active.δ_le {n : ℕ} {p : Cfg 0 n} (h : Active p) :
    p.δ ≤ 1 / (N n : ℝ) := by
  have hn : 0 < (N n : ℝ) := Nat.cast_pos.mpr (N_pos n)
  unfold Cfg.δ
  field_simp
  exact h.small

lemma Active.y_le {n : ℕ} {p : Cfg 0 n} (h : Active p) :
    p.y0 ≤ 1 / (N n : ℝ)^5 := by
  have hn : 0 < (N n : ℝ) := Nat.cast_pos.mpr (N_pos n)
  rw [Cfg.y0,h.c]
  field_simp
  exact h.small

lemma tiny_y {n : ℕ} {p : Cfg 0 n} (h : Active p) (hn : (2:ℝ) ≤ N n) :
    p.y0 ≤ (1 / (N n : ℝ)) * (1 - 1 / (N n : ℝ)) := by
  have h1 : (1:ℝ) ≤ N n := by linarith
  refine h.y_le.trans ?_
  field_simp
  exact one_le_mul_of_one_le_of_one_le (by simpa using one_le_pow₀ h1) (by linarith)

lemma tol_ge (n : ℕ) : 1 / (N n : ℝ) ≤ tolerance n := by
  rw [tolerance, one_div, ← rpow_neg_one]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast N_pos n) (by norm_num)

lemma dawn_active : ∀ᶠ w in dawn.W.f, Active (dawn.cfg w) := by
  filter_upwards [(dawn.scale_small 0 one_pos).eventually (ge_mem_nhds one_pos)] with w hw
  rw [rpow_one, div_le_one (Nat.cast_pos.mpr (N_pos _))] at hw
  exact ⟨rfl,hw⟩

lemma dawn_y : Tendsto (fun w => (dawn.cfg w).y0) dawn.W.f (𝓝 0) := by
  simpa only [Cfg.y0, Setup.cfg_c, show dawn.c = 1 from rfl, one_mul, rpow_ofNat]
    using dawn.scale_small 0 (by norm_num : (0:ℝ)<6)

namespace Beacon

open Probability.Langlands

variable {L G : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Fintype G] [Nonempty G]
  {b : Beacon L G}

lemma Geometry.eventually_clear (hb : b.Geometry) :
    ∀ᶠ n in atTop, ∀ p : Cfg 0 n, Active p → Clear b p := by
  filter_upwards [N_atTop'.eventually (eventually_ge_atTop 2),
    N_atTop'.eventually (eventually_ge_atTop (10 * b.A)),
    N_atTop.eventually (eventually_ge_atTop (Fintype.card G))] with n hn ha hc p hp
  have hn₀ : (0:ℝ) < N n := by linarith
  have hp₁ : 0 < p.c := hp.c.symm ▸ one_pos
  have hf : 0 < reserveFill n :=
    sub_pos.mpr ((div_lt_one hn₀).mpr (by linarith))
  have hu : p.y0 ≤ 1 / (N n : ℝ) :=
    (tiny_y hp hn).trans (mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (by positivity)))
  refine ⟨hp₁, ⟨mul_pos hb.A_pos p.δ_pos, ?_, p.y0_pos hp₁,
    hu.trans ((div_le_one hn₀).mpr (by linarith))⟩,
    ⟨div_pos hb.P_pos hn₀, ?_, hf, sub_le_self _ (by positivity)⟩,
    by unfold reserveFill; linarith,
    ((div_le_iff₀ hf).mpr (tiny_y hp hn)).trans (tol_ge n), ?_⟩
  · refine (mul_le_mul_of_nonneg_left hp.δ_le hb.A_pos.le).trans ?_
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hn₀]; linarith
  · exact (div_le_iff₀ hn₀).mpr (by linarith [hb.P_le])
  · rw [T_eq]
    exact (Nat.mul_le_mul_right _ hc).trans (by rw [← pow_two]; exact Nat.pow_le_pow_right (N_pos n) (by decide))

lemma Geometry.dawn_clear (hb : b.Geometry) :
    ∀ᶠ w in dawn.W.f, Clear b (dawn.cfg w) := by
  filter_upwards [dawn.W_n_top.eventually hb.eventually_clear, dawn_active] with w hw
  exact hw _

variable {S : dawn.Ω → Type} [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)]
  (b) (H : ∀ w, Score L → Score (S w)) (h : ∀ w, S w → EReal)
  (W : ℝ) (x : ∀ w : dawn.Ω, Tray 0 (dawn.n w.2) L)

structure ActiveRun : Prop where
  geom : b.Geometry
  money : 0 < W
  paid : ∀ᶠ w in dawn.W.f, Paid b (dawn.cfg w) (H w) (h w) W (x w)

variable {b H h W x}

lemma ActiveRun.witness (hrun : ActiveRun b H h W x)
    {ℓ u} (hv : Valid ℓ u) (g z) {V : Ax 0 → ℝ}
    (hV : V 0 = u / b.A * (1 - exp (-ℓ))) :
    Witness (L := fun _ => L) dawn H h x (fun _ => b.sig g z ℓ u) V := by
  have hb := hrun.geom
  constructor
  · rintro (j : Ax 0)
    rw [show j = 0 by apply Fin.ext; omega, hV]
    exact mul_pos (div_pos hv.u_pos hb.A_pos)
      (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hv.pos)))
  · intro r hr
    filter_upwards [hb.dawn_clear, hrun.paid,
      dawn_y.eventually (ge_mem_nhds (mul_pos hr hv.u_pos)),
      dawn.flightClear hrun.money hb.A_pos hb.P_pos hv.pos (W*u/b.A) hr] with w hc hx hy hh
    obtain ⟨Y,hY⟩ := fly hb hc hx g z hv ((div_le_iff₀ hv.u_pos).mpr hy) V hV hrun.money
    exact hY.route hh

lemma ActiveRun.credit (hrun : ActiveRun b H h W x)
    {ℓ u} (hv : Valid ℓ u) (g z) {a r} (ha : 0 ≤ a)
    (hr : r < callPayoff (b.sig g z ℓ u).law a / den L) :
    ∃ r' > r, Credit (L := fun _ => L) dawn H h x a (fun _ => b.sig g z ℓ u) r' := by
  have hb := hrun.geom
  let P (t : ℝ) (f : ℕ × ℕ → Score L) := ∃ s, f = fun _ => b.sig g s t u
  have vv {t} (ht : t ∈ Set.Ioc 0 ℓ) : Valid t u := { hv with
    pos := ht.1
    short := ht.2.trans hv.short }
  have hp := div_pos hv.u_pos hb.A_pos
  have hbc : BandCredit (L := fun _ => L) dawn H h x ℓ (u/b.A) (fun _ => (u/b.A)*ℓ) P := by
    refine ⟨hv.pos,hp,fun _ => (mul_pos hp hv.pos).le,rfl,hb.linear_le hv,?_,?_⟩
    · rintro t ht _ ⟨s,rfl⟩
      exact ⟨_,_,⟨_,rfl⟩,⟨_,rfl⟩, Eventually.of_forall fun _ => hb.halve (vv ht) g s⟩
    · rintro t ht _ ⟨s,rfl⟩
      exact hrun.witness (vv ht) g s (Function.update_self ..)
  rw [hb.call hv _ _ _ ha] at hr
  exact hbc.credit ⟨z,rfl⟩ ha hr

lemma ActiveRun.input (hrun : ActiveRun b H h W x)
    (hlow : Lower (L := fun _ => L) dawn H (fun w => (x w).exact (H w)))
    (hlift : ∀ w, IsGLift (dawn.cfg w).Λ (H w)) (hh : ∀ w, IsBudget (h w)) :
    UpperInput (L := fun _ => L) dawn H h x := by
  have hv : Valid (1/10) 1 := ⟨by norm_num, le_rfl, one_pos, le_rfl⟩
  exact ⟨hlow, Eventually.of_forall hlift, Eventually.of_forall hh,
    hrun.paid.mono (fun _ hp => hp.cheap),
    _, (fun _ => _), hrun.witness hv (Classical.ofNonempty) 0 rfl⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Beacon
