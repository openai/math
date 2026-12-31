module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.State
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Refresh
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Move
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Send
import OAI.NumberTheory.Langlands.Price.Compare

/-! # Opening a sweep -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open ArithmeticShtukas

open CategoryTheory UpperHalfPlane Filter
open ArithmeticGeometry.Langlands.Slot Sweep

open Limits
open scoped ZeroObject
open Detect.Signal (Reseed)

variable {R : Route} {i : ℕ}

private lemma gloveRepeat {A : Bow (R.X i).Act} {δ : ℝ}
    (g : Glove R.G (R.carry i) (R.carry i) A.T δ) (d : 0 ≤ δ)
    (j : ℕ) (h : j * δ ≤ 1/2) :
    Glove R.G (R.carry i) (R.carry i) (A^j).T (2 * (j * δ)) := by
  induction j with
  | zero =>
    rw [pow_zero, Bow.one_T, Nat.cast_zero, zero_mul, mul_zero]
    exact ⟨fun _ _ => ⟨fun _ _ a => by simpa, fun _ _ a => by simpa⟩,
      fun _ _ _ => by simp, fun _ a => by simpa⟩
  | succ j ih =>
    rw [Nat.cast_succ] at h ⊢
    specialize ih (by linarith)
    rw [pow_succ, Bow.mul_T]
    refine ⟨fun k l => ((ih.phase k l).trans (g.phase k l)).mono (by linarith), ?_, ?_⟩
    · intro k l X
      apply (g.mass k l _).trans
      apply (mul_le_mul_of_nonneg_left (ih.mass k l X) (by linarith)).trans
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by
        have : 2 * (j*δ) ≤ 1 := by linarith
        linarith [mul_le_mul_of_nonneg_left this d]) (Price.mass_nonneg ..)
    · intro B b
      change R.carry i ((A.T.obj ∘ (A^j).T.obj) '' B)
      rw [Set.image_comp]
      exact g.carry _ (ih.carry _ b)

private lemma pick {B L : Type*} {P : B → L → ℕ → Prop} {k : ℕ}
    (b : Fin k → B) (l : L) (h : ∃ᶠ t in atTop, ∃ j, P (b j) l t) :
    ∃ b l, ∃ᶠ t in atTop, P b l t := by
  obtain ⟨j,f⟩ := frequently_exists.mp h
  exact ⟨_,_,f⟩

variable {s : Show R} {a b C : ℝ} {need : Prop}

private lemma openedResid (sig : Signals s) (cap : a ≤ 2)
    {D ε ε' : ℝ} {S : (R.X (i+1)).Act ⥤ (R.X i).Act} {g : ℝ → (R.X (i+1)).Act → ℝ}
    (cost : Launch R.G i (R.port i) C D S g) (dp : 0 < D)
    {t X} {x : Parcel R (i+1) X} (h : Hot s t (2*a) b ε' x)
    (sm : ε' ≤ 1/16) (m : C * g R.base X ≤ ε) :
    Resid R i R.G.start ε (5*D) ∅ (𝟙 (S.obj X)) where
  budget := by
    have l := sig.low t
    have u := sig.high t
    have p : |s.φ t| ≤ 3/5 :=
      abs_le.mpr ⟨by linarith [R.base_low], by linarith [R.base_high]⟩
    have w : (R.Q (i+1)).Icc (s.φ t - 1/16) (s.φ t + 1/16) X :=
      ⟨fun _ a => h.phase.1 (by linarith), (R.Q _).low_mono h.phase.2 (by linarith)⟩
    apply (cost X p w (f := R.base) (by linarith) (by linarith)).mono m
    rw [mul_comm 5]
    exact mul_le_mul_of_nonneg_left (h.mass.trans (by linarith)) dp.le
  bound := Remainder.id _ ⟨(R.Q i).low_zero _ (isZero_zero _),
    fun z => False.elim (by unfold Sweep.Grid.start at z; omega)⟩

lemma Ready.opened (h : Ready s need a b (i+1)) (sig : Signals s)
    (plan : Program s C) (re : Reseed) (cap : a ≤ 2)
    (day : i+1=turn R.G ∨ i+1=dawn R.G) : Vaulted s need (2*a) (b/C) i R.G.start := by
  rintro ε ⟨ep,es⟩
  obtain ⟨k,kh⟩ := exists_nat_gt (6*C/ε)
  have cp := plan.large
  rw [div_lt_iff₀ ep] at kh
  have kp : (0 : ℝ) < k := pos_of_mul_pos_left (by linarith : (0 : ℝ) < k*ε) ep.le
  have kn : 0 < k := by exact_mod_cast kp
  obtain ⟨e,e0,w⟩ : ∃ e, 0 < e ∧ 10000*e ≤ ε := ⟨ε/10000, by positivity, by linarith⟩
  have sm : Small e := ⟨e0, by linarith⟩
  obtain ⟨δ,d,kd⟩ : ∃ δ, 0 < δ ∧ k * δ ≤ e := ⟨e/k, by positivity,
    (mul_div_cancel₀ _ kp.ne').le⟩
  have de : δ ≤ e :=
    (le_mul_of_one_le_left d.le (by exact_mod_cast kn : (1 : ℝ) ≤ k)).trans kd
  obtain ⟨A,S,p,r⟩ := plan.prep i k day kn δ d
  obtain ⟨D,dp,cost⟩ := p.cost
  refine ⟨5*D, by positivity, ?_⟩
  intro μ pos
  obtain ⟨B,f⟩ := h e sm (μ/4) (by positivity)
  apply pick (fun j : Fin k => moved S (moved (A^j.val).T B)) ∅
  apply (f.and_eventually (r.and (p.refresh re sig cap cp sm d.le kn kd b))).mono
  rintro t ⟨⟨X,x,hx,vault⟩,⟨_,rel⟩,fresh⟩
  obtain ⟨j,Z,y,hy,⟨_,⟨f,_,t'⟩,l⟩,miss⟩ := fresh X x hx
  obtain ⟨z,hz,_⟩ := hy.send (by linarith) (by linarith) d.le
    (ε' := ε) (by linarith) p.exact p.gloveS rel
  refine ⟨j,_,z,hz,_,𝟙 _, openedResid sig cap cost dp hy (by linarith) ?_, ?_⟩
  · apply (mul_le_mul_of_nonneg_left miss (by linarith : 0 ≤ C)).trans
    rw [← mul_div_assoc, div_le_iff₀ kp]
    linarith
  intro req
  obtain ⟨M,v,u⟩ := vault req
  have jle : (j.val:ℝ) ≤ k := by exact_mod_cast j.isLt.le
  have jd := (mul_le_mul_of_nonneg_right jle d.le).trans kd
  have u' := u.move (A^j.val).exactT (gloveRepeat p.gloveT d.le j.val (by linarith))
    (by linarith) (ε' := ε/2) (μ' := μ/2) (by linarith) (by linarith)
  have u'' := u'.pre (f := f) ⟨_,_,t', (R.Q _).low_mono l (by linarith)⟩
  exact ⟨_,_,u''.move p.exact p.gloveS (by linarith) (by linarith) (by linarith),
    compare_id _ _ pos.le⟩

lemma Signals.ready (sig : Signals s) : Ready s False 1 (1/2) (dawn R.G) := by
  intro ε sm μ _
  exact ⟨(∅,∅), (sig.hot sm.1).frequently.mono fun _ ⟨_,_,h⟩ => ⟨_,_,h,False.elim⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
