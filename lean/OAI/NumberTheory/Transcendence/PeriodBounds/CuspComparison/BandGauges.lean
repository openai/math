module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.BandCoordinates
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CoarsePartition
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.DigitWindow


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Noon

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT ThetaGates Filter
open scoped UpperHalfPlane MatrixGroups Alphabet

variable [Digit]

private theorem pitch {k : ℝ} (h : 1 ≤ k) :
    ∃ P, Reed P ∧ RadixGauge Digit.val k P := by
  obtain ⟨p,hp,hk⟩ := window_exists (Real.one_le_sqrt.mpr h)
  have hd : (1:ℝ) ≤ Digit.val := by exact_mod_cast Digit.prime.one_lt.le
  refine ⟨_, ⟨p,rfl⟩, h, ?_, ?_⟩ <;> push_cast
  · rwa [mul_comm]
  exact hp.trans (le_mul_of_one_le_left (by positivity) hd)

private theorem notes {P : ℕ} {l : Level} (rd : Reed P)
    (dvd : P ∣ l.N) (pw : Lamp.Powered l) :
    ∃ u v, Range P l u v := by
  obtain ⟨i,rfl⟩ := rd
  obtain ⟨j,k,hj,hk⟩ := pw.2
  have hij : i ≤ j :=
    (pow_le_pow_iff_right₀ Digit.prime.one_lt).mp
      ((Nat.le_of_dvd (NeZero.pos _) dvd).trans hj.le)
  exact ⟨i+k,j-i,pw,⟨_,rfl⟩, by rw [hk,pow_add], by rw [hj,←pow_add,Nat.add_sub_cancel' hij]⟩

private theorem reach (gr : Grids) (hf : Digit.val = 2 ∨ Digit.val = 5)
    {P : ℕ} (rd : Reed P) :
    ∀ᶠ u in atTop, ∀ v, ∃ l, Range P l u v := by
  obtain ⟨i,rfl⟩ := rd
  have pn (j : ℕ) : ¬ 3 ∣ Digit.val ^ j :=
    hf.elim (fun e => by rw [e]; exact gr.dyadic _) (fun e => by rw [e]; exact gr.quinary _)
  filter_upwards [eventually_ge_atTop i] with u hu v
  refine ⟨⟨_,_,pn (i+v),pn (u-i)⟩, ⟨hf,_,_,rfl,rfl⟩, ⟨_,rfl⟩, ?_, pow_add ..⟩
  change _ * _ ^ _ = _
  rw [← pow_add,Nat.add_sub_cancel' hu]

variable {P : ℕ} {l : Level} {u v : ℕ}

private lemma pos (r : Range P l u v) : 0 < P := by
  obtain ⟨_,rfl⟩ := r.reed
  exact pow_pos Digit.prime.pos _

private theorem grow (P G : ℕ) :
    ∀ᶠ n in atTop, ∀ l, Range P l n n → G ≤ l.N ∧ G ≤ l.M := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt Digit.prime.one_lt).eventually
    (eventually_ge_atTop (P * G))] with n hd l r
  change P * G ≤ Digit.val ^ n at hd
  have hp := pos r
  rw [r.high]
  refine ⟨?_, le_of_mul_le_mul_left ?_ hp⟩
  · exact (Nat.le_mul_of_pos_left _ hp).trans (hd.trans (Nat.le_mul_of_pos_left _ hp))
  rwa [r.low]

private theorem spread (G : ℕ) :
    ∃ G' : ℕ, ∀ P l u v, Range P l u v → G' ≤ l.M → G ≤ u :=
  ⟨Digit.val ^ G,fun _ _ _ _ r h =>
    (pow_le_pow_iff_right₀ Digit.prime.one_lt).mp
      (r.low ▸ h.trans (Nat.le_mul_of_pos_left _ (pos r)))⟩

open Matrix

/-- On repeated planes take any one pair (cf. Skyline.moves, real case). -/
public lemma op_plane (J : Region) (ι : Type) [Fintype ι] (i : ι) (γ : SL(2,ℤ))
    (x : Labels (J.all (ι × Bool))) :
    LPerm (Word J) γ (fun t => x (i,t)) = fun t => J.op (scene ι γ) x (i,t) := by
  classical
  erw [LPerm_apply, J.op_eq, map_scene]
  change ι × Bool → Word J at x
  funext t
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, scene_apply]
  simp []
  rfl

private lemma bridge (J : Region) (n : ℕ) (h : Digit.val ^ J.len = n) :
    ∃ e : Labels (J.all Duo) ≃ Plane (ZMod n),
      (∀ x i, (e x i).val = (x ((),i)).val) ∧
      ∀ (γ : SL(2,ℤ)) x, LPerm _ γ (e x) = e (J.op (scene Unit γ) x) := by
  subst n
  exact ⟨Equiv.arrowCongr (Equiv.punitProd Bool : Duo ≃ Bool) (Equiv.refl (Word J)), fun _ _ => rfl,
    op_plane J Unit ()⟩

private theorem sound (r : Range P l u v) : ∃ e, DigitCoordinates P l (stretch u v) e := by
  let J := stretch u v
  let B := J.all Duo
  have both : Straddles B := fun _ => ⟨by simp [Region.dark,B,J,stretch],
    by simp [Region.dark,B,J,stretch]⟩
  have len : J.len = v + u := by
    simp [J,stretch,Region.len]; omega
  obtain ⟨e,val,op⟩ := bridge J (l.N * l.M) (by
    rw [len,pow_add,r.high,←r.low]
    ring)
  have xy (x : Labels B) (i) : l.spos P (e x) i = x.xy ((),i) := by
    change ((P:ℝ)*l.M)⁻¹ * ((e x i).val : ℝ) = ((Digit.val:ℝ) ^ (-(u:ℤ))) * ((x ((),i)).val : ℝ)
    rw [val,← Nat.cast_mul,r.low,Nat.cast_pow,_root_.zpow_neg,_root_.zpow_natCast]
  refine ⟨e,xy,op, fun τ x => ?_, fun A => ?_⟩
  · unfold Level.query
    simp_rw [xy]
    rfl
  · have h (x : l.S) (i) :
        (coarse ∘ e.symm) x ((),i) = l.coarse P x i := by
      rw [Function.comp_apply,coarse,← xy,Equiv.apply_symm_apply]
      rfl
    rw [both.step A, run_reread Therm.unit.le]
    refine (reread_congr Therm.unit.le (g := l.coarse P) ?_ ?_).trans ?_
    · intro x y eq
      funext i
      rw [← h, ← h, eq]
    · intro x y eq
      funext ⟨_,i⟩
      rw [h,h,eq]
    · change reread A 0 1 _ = _
      rw [reread, sub_zero, Arena.shift_zero]

omit [Digit] in
public theorem Pipes.of_prerequisites (gr : Grids) : Pipes where
  pitch := Noon.pitch
  notes := Noon.notes
  chord h := ⟨h.high.symm ▸ dvd_mul_right .., by
    rw [h.low,h.high,Nat.mul_div_cancel_left _ (pos h), pow_right_strictMono₀ Digit.prime.one_lt |>.injective.eq_iff]
    exact eq_comm, sound h⟩
  reach := Noon.reach gr
  grow := Noon.grow
  spread := Noon.spread

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Noon
