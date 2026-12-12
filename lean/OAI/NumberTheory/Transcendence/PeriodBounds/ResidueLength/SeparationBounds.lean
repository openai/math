module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ResidueSeparation
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ResiduePreparation

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ResidueTerms

open Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped NNReal unitInterval

private lemma smallAux {ε : ℝ} (he : 0 < ε) (U : ℝ) (N : ℕ) :
    ∃ r : ℝ, ∀ s : ℝ, r ≤ s → Fee U N ≤ ε*s :=
  ⟨_, fun _ h => (div_le_iff₀' he).mp h⟩

private lemma budget {w D s : ℝ} (hs : 0 ≤ s) (hw : w ≤ D*s^2) :
    √w ≤ √D * s := by
  apply (Real.sqrt_le_sqrt hw).trans
  rw [Real.sqrt_mul' _ (sq_nonneg s), Real.sqrt_sq hs]

private lemma manyAux {D ε : ℝ} (he : 0 < ε) (T : ℝ) (ht : 0 ≤ T) :
    ∃ n : ℕ, ∀ w s : ℝ, 0 ≤ s → w ≤ D*s^2 → T * √w / √(n+1:ℝ) ≤ ε*s := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((T * √D / ε)^2)
  have q : T * √D ≤ ε*√(n+1:ℝ) :=
    (div_le_iff₀' he).mp (Real.le_sqrt_of_sq_le (by linarith))
  refine ⟨n, fun w s hs hw => (div_le_iff₀ (by positivity)).mpr ?_⟩
  refine (mul_le_mul_of_nonneg_left (budget hs hw) ht).trans ?_
  rw [← mul_assoc, mul_right_comm ε s]
  exact mul_le_mul_of_nonneg_right q hs

variable [Arena.Facts]

private lemma cost [Digit] {A : Arena} {X : Type} [Alphabet X] [AddCommGroup X]
    {x : A X} {T : ℝ} (hx : Caps 0 T x) :
    dist x (A.anchor X 0) ≤ T*√(width X) := by
  have := hx.ordered
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  refine hx.dist_lower.trans ?_
  rw [mul_pow, Real.sq_sqrt (width_nonneg X), sub_zero, zero_mul, sub_zero, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Upper.length_le hx.upper) hx.ordered

private lemma same [Digit] {A : Arena} {X Q K : Type} [AddCommGroup X]
    [AddCommGroup Q] [AddCommGroup K]
    {e f : X ≃ Q × K} (g : GoodChart e)
    {x : A X} {T : ℝ} (hx : Caps 0 T x)
    {N : ℕ} (h : BoundedCarries g N f) :
    gradeQ e x = gradeQ f x ∧ gradeK e x = gradeK f x := by
  obtain ⟨g',hi,hp⟩ := h.1
  have tri : Triangular f e id id id :=
    g'.triangular g (.id _) id id
      (fun z => DFunLike.congr_fun hp z)
      (fun k => DFunLike.congr_fun hi.symm k)
  let i : (Y : Type) → Y ≃ Y := Equiv.refl
  have p := gradeQ_section g f (i _) (i _) (i _) tri hx
  have q := gradeK_section g f (i _) (i _) (i _) tri hx
  change gradeQ f (run idG x) = run idG _ at p
  change gradeK f (run idG x) = run idG _ at q
  rw [run_id,run_id] at p q
  exact ⟨p.symm,q.symm⟩

private theorem prep {ε : ℝ} (he : 0 < ε) (D : ℝ) (T : ℝ≥0) :
    ∃ a t m, T ≤ a ∧ Prepared ε D T a t m := by
  let K := (T:ℝ)*√D+ε
  have Kp : 0 < K := by unfold K; positivity
  have eK : ε ≤ K := le_add_of_nonneg_left (by positivity)
  let t : I := ⟨ε/32/K, by positivity,
    (div_le_iff₀ Kp).mpr (by linarith)⟩
  have tp : 0 < (t:ℝ) := by dsimp [t]; positivity
  have lim : (t:ℝ) * ((T:ℝ)*√D) ≤ ε/32 := by
    refine (mul_le_mul_of_nonneg_left (show (T:ℝ)*√D ≤ K from le_add_of_nonneg_right he.le)
      tp.le).trans ?_
    exact (div_mul_cancel₀ _ Kp.ne').le
  let a : ℝ≥0 := ⟨(T:ℝ)/t, by positivity⟩
  have eq : (t:ℝ)*(a:ℝ) = T := mul_div_cancel₀ _ tp.ne'
  obtain ⟨m,hm⟩ := manyAux (D := D) (show 0 < ε/16 by positivity) T T.2
  refine ⟨a,t,m, NNReal.coe_le_coe.mp ?_, ?_⟩
  · rw [← eq]
    exact mul_le_of_le_one_left a.2 t.property.2
  intro J ja N
  obtain ⟨r,hr⟩ := smallAux (show 0 < ε/8 by positivity) (J+2*a) N
  refine ⟨max r 0, ε/24, by positivity, ?_⟩
  intro dg A G X Q Z Y R _ _ _ _ _ _ _ _ _ _ e₁ e₂ d₁ d₂ g i h j x hx s hs hw hd
  obtain ⟨sr,sp⟩ := max_le_iff.mp hs
  rw [(same i (hx.gradeK g) j).1, (same g hx h).2]
  obtain ⟨g',_⟩ := h.1
  obtain ⟨i',_⟩ := j.1
  refine (G.process_error eq ja g' hx i' m).trans ?_
  open scoped Alphabet in
    have ce := (carryCost_le h.2 (show 0 ≤ J+2*a by linarith [NNReal.coe_nonneg a])).trans (hr s sr)
  open scoped Alphabet in
    have cd := (carryCost_le j.2 (show 0 ≤ J+2*a by linarith [NNReal.coe_nonneg a])).trans (hr s sr)
  have dm : dist x (A.anchor X 0) / √(m+1:ℝ) ≤ ε/16*s :=
    (div_le_div_of_nonneg_right (cost hx) (Real.sqrt_nonneg _)).trans (hm _ _ sp hw)
  have td : (t:ℝ) * dist x (A.anchor X 0) ≤ ε/32*s := by
    refine (mul_le_mul_of_nonneg_left
      ((cost hx).trans (mul_le_mul_of_nonneg_left (budget sp hw) T.2)) tp.le).trans ?_
    rw [← mul_assoc (T:ℝ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right lim sp
  rw [mul_div_assoc 2, mul_assoc 4]
  linarith only [td,hd,ce,cd,dm]

open scoped Alphabet

public theorem Claims.of_prerequisites [CyclicCoordinates.Claims] : Claims where
  separation he _ _ hx _ hh := Arena.separation he hx ((sub_zero _).le.trans hh)
  insertRule _ := Tray.insert_rule
  remove e T x hx n := by
    refine ⟨Tray.dilutes .., Tray.dilutes .., ?_, ?_, cost hx⟩
    · have a := dist_gradeQ e x (Arena.anchor _ _ 0)
      rw [gradeQ_anchor, ← Arena.dist_shift_shift _ _ _ T, Arena.shift_anchor, zero_add] at a
      exact a
    · have a := dist_gradeK e x (Arena.anchor _ _ 0)
      rw [gradeK_anchor] at a
      exact a
  many he := manyAux he
  change_law G X Q K _ _ _ _ _ _ e he D N hn u hu U J x hx hy := by
    have c := hx.shift J
    have b := hy.shift J
    rw [neg_add_cancel,sub_add_cancel] at c b
    refine (G.run_estimate c b e).trans ?_
    rw [Arena.run_shift,dist_self,zero_add]
    exact carryCost_le ((CyclicCoordinates.Claims.formula D he u hu).byte.trans
      (Nat.pow_le_pow_right (by decide) hn)) c.ordered
  small he := smallAux he
  refit he D N hn := by
    obtain ⟨u,hu⟩ := CyclicCoordinates.Claims.lifts D he.proj he.surjective
    obtain ⟨f,hf,i,p,h⟩ := CyclicCoordinates.Claims.forms D he u hu
    exact ⟨f, ⟨hf,i.symm,p.symm⟩,
      (CyclicCoordinates.Claims.formula D hf u h).byte.trans (Nat.pow_le_pow_right (by decide) hn)⟩
  prepare he := prep he

end OAI.NumberTheory.Transcendence.PeriodBounds.ResidueTerms
