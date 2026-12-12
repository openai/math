module

public import OAI.NumberTheory.Transcendence.Exponential.RR.SSmart
public import OAI.NumberTheory.Transcendence.Exponential.RR.SCore
import OAI.NumberTheory.Transcendence.Exponential.RR.SShift
import OAI.NumberTheory.Transcendence.Exponential.RR.SPolynomial
import OAI.NumberTheory.Transcendence.Shared.PowBound

/-!
# Putting together the analytic engine

Sensitivity to monodromy passes from regular responses through all
the scalar wiring without multiplying ranks. In particular, use a
single shifted response in the finite-place supplement.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.S

open Matrix MatrixApprox Filter
open Real (exp log)
open scoped Kronecker Matrix.Norms.Frobenius

variable {V W U H : Type} [Fintype V] [DecidableEq V] [Fintype H]
variable {P R Q h : ℝ} {c L m n : ℕ}

private lemma cheap_bound
    (hD : 1 ≤ R^c) (hh : 1 ≤ h) (hP : P ≤ h)
    (hV : Charge V P) (hH : Charge H P)
    {p : Program L m n ℂ} (hp : p.Small h) (hm : (m:ℝ) ≤ h) (hn : (n:ℝ) ≤ h)
    {F : Port V H ℂ} (hF : LightArch P R c F) :
    MatSmall (15*h*R^c) (p.run F) :=
  (hp.exec (hF.rsp_small hH.nonneg hD hH hP hm hn)
    (hV.mono hP) hm hn (by positivity)).mono (by nlinarith)

private lemma extract_Z {A B : Matrix V V ℂ} {a r d t : ℝ}
    (hV : Charge V d) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hA : MatSmall a A) (hB : MatSmall a B) (h : Near r (-t-d) A B) :
    ∃ Z : Matrix V V ℂ, ‖Z‖ ≤ exp (a+2+d) ∧
        Z.rank ≤ r ∧ ‖A - B - Z‖ ≤ exp (-t) := by
  obtain ⟨Z,hr,hs⟩ := h
  refine ⟨Z, hV.frobenius ?_, hr, by simpa using hV.frobenius hs⟩
  rw [← sub_sub_self (A-B) Z]
  exact ((hA.sub hB).sub hs).mono (by
    simp only [max_self]
    rw [max_eq_left (by linarith [hV.nonneg])]
    linarith)

private lemma rate {k S B r τ : ℝ} (hk : 1 ≤ k) (hS : 1 ≤ S) (hB : 1 ≤ B)
    (hr : k*S^2 ≤ r) (hτ : 0 ≤ τ) :
    τ*k*(B*S)*(1+log (B*S)) ≤ τ*B*r*(1+log B) := by
  have hlog := Real.log_nonneg hB
  calc
    _ ≤ τ*k*(B*S)*(S*(1+log B)) := by
      gcongr
      rw [Real.log_mul (by positivity) (by positivity)]
      nlinarith [Real.log_le_sub_one_of_pos (show 0 < S by positivity)]
    _ = τ*B*(k*S^2)*(1+log B) := by ring
    _ ≤ _ := by gcongr

variable {K : Subfield qbar} {c' : ℕ} {k S : ℝ}

private lemma sensitive [Nonempty V] [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    {s : Scene} (hresp : Responds s k P)
    (hD : 1 ≤ R^c) (hP : 1 ≤ P) (hk : 1 ≤ k) (hS : 2 ≤ S) (hr : k*S^2 ≤ R^c')
    (hL : P ≤ L) (hQ : L ≤ Q) (hh : Q ≤ h) (hcost : 100*h*R^c ≤ Q*S)
    (hV : Charge V P) (hH : Charge H P)
    {p : Program L m n qbar} (hp : p.Ready K h)
    {F : Port V H qbar} (hF : Light K P R c F)
    {σ : qbar →+* ℂ} {C : Coord (W × U) V ℂ} (hC : C.Small (10*P))
    {τ} (ht : 0 ≤ τ) (hc : Comparison P R c s (F.map σ) C τ) :
    Sensitive P R c' Q ((p.run F).map σ) C τ := by
  have hu := hV.coord C
  have : Nonempty (W × U) := Fintype.card_pos_iff.mp (C.card ▸ Fintype.card_pos)
  have : Nonempty W := this.map Prod.fst
  rw [← Program.run_map]
  have hl : L ≤ h := hQ.trans hh
  have hq : 1 ≤ Q := hP.trans (hL.trans hQ)
  have hh' : 1 ≤ h := hq.trans hh
  have hcP := hL.trans hl
  obtain ⟨H₀,_,F₀,e₀,e,w₀,hF₀,eqd,hg,rank⟩ := hc
  have hH₀ : Charge H₀ P := ⟨hH.nonneg,w₀⟩
  have hp' := hp.arch σ
  have hf := hF.arch σ
  have hj := cheap_bound hD hh' hcP hu.right hH₀ hp' hp.m_le hp.n_le hF₀
  have hd : h ≤ h*R^c := le_mul_of_one_le_right (by positivity) hD
  have hr' : S ≤ R^c' := le_trans (by nlinarith only [hk,hS]) hr
  have hs := hcost.trans (mul_le_mul_of_nonneg_left hr' (by positivity))
  refine ⟨_, ((hu.right.product (.fin hl)).frobenius hj).trans
    (Real.exp_le_exp.mpr (by linarith)), ?_⟩
  intro B hB
  have hBS := hcost.trans (mul_le_mul_of_nonneg_right hB (by positivity))
  have hY : h ≤ B*S := by linarith
  have hY' : 2*B ≤ B*S := by nlinarith only [hS,hq.trans hB]
  have he := hresp hD hV hu hH hH₀ hf hF₀ eqd hC e e₀ ht hg rank
    (hcP.trans hY) (hp.m_le.trans hY) (hp.n_le.trans hY)
    (by apply le_trans _ hBS; gcongr; linarith [hp.n_le])
  have hrun := hp'.near he (hu.mono hcP) hp.m_le hp.n_le
  rw [← Program.change_exec, ← Program.amplify_exec] at hrun
  have cw := wide_small (Fin L) hC
  have hact := (cheap_bound hD hh' hcP hV hH hp' hp.m_le hp.n_le hf).change cw cw
  have hlog := (hV.product (.fin hl)).log
  obtain ⟨Z,hZ,r,e⟩ := extract_Z (hu.product (.fin hl))
    (by positivity : 0 ≤ 50*h*R^c) (by linarith : 0 ≤ B)
    (hact.mono (by linarith only [hd,hlog,hcP,hh']))
    ((amplify_small W hj).mono (by linarith only [hd,hh']))
    (hrun.mono le_rfl (by linarith only [hcP,hBS,hY',hd,hh']))
  rw [Coord.change, wide_mat, wide_inv] at e
  exact ⟨Z, hZ.trans (Real.exp_le_exp.mpr (by linarith only [hd,hs,hcP,hh'])),
    r.trans (mul_le_mul_of_nonneg_right (by
      gcongr 1
      exact rate hk (one_le_two.trans hS) (hq.trans hB) hr ht) (by positivity)), e⟩

private lemma select {X : Type} [Nonempty X] (p : ℝ → X → Prop)
    (mono : ∀ {a b x}, p a x → a ≤ b → p b x) :
    ∃ x, ∀ a : ℝ, 1 ≤ a → (∃ y, p a y) → p (2*a) x := by
  classical
  by_cases h : ∃ n : ℕ, ∃ y, p n y
  · obtain ⟨x,hx⟩ := Nat.find_spec h
    refine ⟨x, fun a ha ⟨y, hy⟩ => mono hx ?_⟩
    have le : Nat.find h ≤ ⌈a⌉₊ := Nat.find_min' h ⟨y, mono hy (Nat.le_ceil _)⟩
    exact (Nat.cast_le.mpr le).trans (by linarith [Nat.ceil_lt_add_one (show 0 ≤ a by positivity)])
  · refine ⟨Classical.ofNonempty, fun a _ ⟨y, hy⟩ => ?_⟩
    exact (h ⟨_, y, mono hy (Nat.le_ceil _)⟩).elim

private def CanMake (σ : qbar →+* ℂ) (K : Subfield qbar)
    (F : Port V H qbar) (L : ℕ) (M : Matrix V V ℂ)
    (cost : ℝ) (x : Gate V L qbar) : Prop :=
  ∃ (m n : ℕ) (p : Program L m n qbar), p.run F = x ∧ p.Ready K cost ∧
    ‖(p.run F).map σ - M ⊗ₖ 1‖ ≤ exp (-L)

private lemma select_make (σ : qbar →+* ℂ) (K : Subfield qbar)
    (F : Port V H qbar) (L : ℕ) (M : Matrix V V ℂ) :
    ∃ x, ∀ cost : ℝ, 1 ≤ cost → (∃ y, CanMake σ K F L M cost y) →
      CanMake σ K F L M (2*cost) x :=
  select _ (by
    rintro _ _ _ ⟨m,n,p,e,hp,acc⟩ le
    exact ⟨m,n,p,e,hp.mono le,acc⟩)

public theorem Smart.assemblyStep (acc : AccuracyCore) (response : ResponseCore) : Smart := by
  refine ⟨⟨fun σ K _ _ _ _ _ F L M => (select_make σ K F L M).choose⟩, ?_⟩
  intro s₀ γ menu fin Δ ε hε c
  obtain ⟨b,hb,accuracy⟩ := acc s₀ γ
  let a := 2*b
  have ha : 1 ≤ a := by linarith only [hb]
  obtain ⟨t,ht,shift⟩ := shift_program Δ hε
  obtain ⟨k,hk,resp⟩ : ∃ k, 1 ≤ k ∧ ∀ s ∈ menu, ∀ᶠ P in atTop, Responds s k P :=
    ((eventually_ge_atTop 1).and (fin.eventually_all.mpr (fun s _ => response s))).exists
  have pow : PowBound (fun R => k*(100*t*a*(R^c)^2)^2) (fun R => R) := by fun_prop
  filter_upwards [pow.bound] with c' hc'
  filter_upwards [eventually_ge_atTop 1, fin.eventually_all.mpr resp]
    with P hP hresp R hR σ₀ i hi K hiK V H _ _ _ _ wV wH F hF hD e L hL
  have hV : Charge V P := ⟨by positivity,wV⟩
  have hH : Charge H P := ⟨by positivity,wH⟩
  have hrc : 1 ≤ R^c := one_le_pow₀ (one_le_two.trans hR)
  obtain ⟨m,n,p,hp,accurate⟩ := accuracy hP hrc hV hH hi hiK F hF hD e L hL
  obtain ⟨m,n,p,eq,hp,accurate⟩ := (select_make σ₀ K F L (e.target γ)).choose_spec
    _ (one_le_mul_of_one_le_of_one_le hb (one_le_mul_of_one_le_of_one_le (hP.trans hL) hrc))
    ⟨_,m,n,p,rfl,hp,accurate⟩
  simp only [← eq]
  rw [← mul_assoc] at hp
  let S := 100*t*a*(R^c)^2
  have hS : 2 ≤ S := by
    unfold S
    calc
      (2:ℝ) ≤ 100*1*1*(1:ℝ)^2 := by norm_num
      _ ≤ _ := by gcongr
  have hr : k*S^2 ≤ R^c' := hc' R hR
  have hS' : S ≤ R^c' := le_trans (by nlinarith only [hk,hS]) hr
  have sp {Q : ℝ} (hQ : L ≤ Q) : Q ≤ a*(Q*R^c) := by
    have : 0 ≤ Q := (Nat.cast_nonneg _).trans hQ
    exact (le_mul_of_one_le_right this hrc).trans
      (le_mul_of_one_le_left (by positivity) ha)
  have h0 := sp le_rfl
  have hcost : 100*(a*(L*R^c))*R^c ≤ L*S := by
    apply le_trans (le_mul_of_one_le_right (by positivity) ht)
    exact le_of_eq (by dsimp [S]; ring)
  have cash := hp.run hrc hV hH (hL.trans h0) (hP.trans (hL.trans h0)) hF
  refine ⟨⟨cash.mem,cash.sized.mono ?_,accurate⟩, ?_, ?_⟩
  · exact le_trans (by gcongr; norm_num) (hcost.trans
      (mul_le_mul_of_nonneg_left hS' (Nat.cast_nonneg _)))
  · intro s hs σ W U _ _ _ _ C hC τ hτ hcmp
    exact sensitive (hresp s hs) hrc hP hk hS hr hL le_rfl h0 hcost hV hH hp hF
      (hC.mono (by linarith only [hP])) hτ hcmp
  intro K' hK' hΔ G hG Q hQ ι _ d M hM
  have hq := hP.trans (hL.trans hQ)
  have hh := sp hQ
  obtain ⟨N,u,hu,huapprox⟩ :=
    shift (hq.trans hh) (hL.trans (hQ.trans hh)) hh hΔ
      ((hp.mono (by gcongr)).enlarge hK') F G
  let h := t*(a*(Q*R^c))
  have hh' : Q ≤ h := hh.trans (le_mul_of_one_le_left (by positivity) ht)
  have cost : 100*h*R^c = Q*S := by dsimp [h,S]; ring
  refine ⟨M.exportGate (u.run G), (hM.exportGate hP hV
    (hu.run hrc hV hH (hL.trans (hQ.trans hh')) (hq.trans hh') hG)).mono le_rfl ?_, ?_, ?_⟩
  · change 6*P + 2*L + 16*h*R^c ≤ _
    apply le_trans _ (mul_le_mul_of_nonneg_left hS' (by positivity))
    rw [← cost]
    nlinarith only [hL,hQ,hh',hrc,hq]
  · intro p' _ σ x T hT hshift
    rw [hT.exportGate]
    exact huapprox σ T hshift
  · intro s hs σ x hx T hT W U _ _ _ _ C hC τ hτ hcmp
    rw [hT.exportGate,sensitive_change]
    exact sensitive (hresp s hs) hrc hP hk hS hr hL hQ hh' cost.le hV hH hu hG
      ((hC.comp (hM.small hP hx hT)).mono (by linarith only [hP,hV.log])) hτ hcmp

public theorem Engine.assemblyStep (acc : AccuracyCore) (response : ResponseCore) : Engine :=
  (Smart.assemblyStep acc response).engine

end OAI.NumberTheory.Transcendence.Exponential.RR.S
