module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.Kit.ShearExposure

/-! # Real tile inequalities -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tile

open Real ArithmeticGeometry.Langlands.Pack Digit
open scoped Pointwise

lemma exists_scales {m prec : ℝ} (hm : 0 ≤ m) (hm' : m ≤ prec) :
    ∃ c f, Scales c f m prec := by
  have pos : 0 < log 2 := log_pos (by norm_num)
  have one : log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    exact (by norm_num : (2:ℝ) ≤ 1+1).trans (add_one_le_exp 1)
  let n (x : ℝ) := ⌈x / log 2⌉₊
  have e (x) : exp (n x * log 2) = N (n x) := by rw [exp_nat_mul,exp_log (by norm_num)]; rfl
  have lo x : exp x ≤ N (n x) := by
    rw [← e]
    exact exp_le_exp.mpr ((div_le_iff₀ pos).mp (Nat.le_ceil _))
  have hi x (hx : 0 ≤ x) : N (n x) ≤ exp (x+1) := by
    rw [← e,exp_le_exp]
    have h : (n x : ℝ) - 1 < x / log 2 :=
      sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity))
    linarith [(lt_div_iff₀ pos).mp h]
  obtain ⟨f,hf⟩ := Nat.exists_eq_add_of_le (show n m ≤ n prec from
    Nat.ceil_mono (by gcongr))

  exact ⟨n m, f, lo _, hi _ hm, hf ▸ lo prec, hf ▸ hi prec (hm.trans hm')⟩

lemma zero_small {W : Box ℝ} (h : W.Valid) (p D) :
    W.Small p W.err 0 D := by
  obtain ⟨t,ht,ht'⟩ := h.double
  have h0 (n : ℕ) : 0 ∈ n • W.carrier := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul]
      simpa using Set.add_mem_add ih (show (0:ℝ) ∈ W.carrier from h.zero)
  refine ⟨t,ht,?_⟩
  rintro _ ⟨x,hx,_,⟨_,_,rfl⟩,rfl⟩
  simp only [zero_mul,add_zero]
  refine ⟨x,ht' ?_,by rw [dist_self]; exact (exp_pos _).le⟩
  rw [show (64:ℕ) = 8 + 56 from rfl,add_nsmul]
  simpa using Set.add_mem_add hx (h0 56)

/-- Common budget. -/
def price (r : ℕ) := ((r:ℝ) + 16)^44 * ((r:ℝ) + 16)

lemma rate (r : ℕ) (J : ℝ) (hJ : 1 ≤ J) :
    ∃ R : Rate r, J ≤ R.J ∧ exp J ≤ R.size 0 ∧ R.cost 44 = price r * J := by
  let R : Rate r := ⟨((r:ℝ)+16)*J, le_mul_of_one_le_right (by positivity) hJ⟩
  have h : J ≤ R.J := le_mul_of_one_le_left (zero_le_one.trans hJ)
    (by linarith [Nat.cast_nonneg (α := ℝ) r])
  exact ⟨R,h,by rwa [Rate.size,R.cost_zero,exp_le_exp], (mul_assoc ..).symm⟩

variable [HAPI]

theorem prove_exposure [HProd] : ExposureAPI := by
  refine ⟨exists_scales, zero_small, fun r => ⟨price r, by unfold price; positivity, ?_⟩⟩
  intro W hv c f prec hs
  obtain ⟨S,⟨fill⟩⟩ := fill_exists c f W.pts ⟨0,hv.zero⟩ hv.bound (sep_mesh hv.sep hs.coarse)
  refine ⟨S, ?_, ?_⟩
  · intro A B a J hJ hA hB ha
    obtain ⟨R,h,h',he⟩ := rate r J (hv.slack.trans hJ)
    let k : Kit r c f := ⟨W,hv,S,prec,hs,R,hJ.trans h,fill⟩
    exact k.shearTests (fun i => (hA i).trans h') (fun i => (hB i).trans h')
      (ha.trans (exp_le_exp.mpr (sub_le_sub h le_rfl))) he.le
  · intro A B a J P _ _ u hJ hA hB ha
    obtain ⟨R,h,h',he⟩ := rate r J (hv.slack.trans hJ)
    let k : Kit r c f := ⟨W,hv,S,prec,hs,R,hJ.trans h,fill⟩
    exact k.probeTests u (fun i => (hA i).trans h') (fun i x => (hB i x).trans h')
      (fun x => (ha x).trans (exp_le_exp.mpr (sub_le_sub h le_rfl))) he.le

variable {Ω : Type} {r c f n : ℕ}

lemma raw_predict (R : Rate r) (p : FinLaw Ω)
    (X : Ω → Fin r → Digit (c+f)) (Y : Ω → Fin r → Cell c f)
    (h : ∀ i, Close R p (N (c+f)) n (fun x => (X x i).toReal) (fun x => Cell.val (Y x i)))
    {err} (he : R.cost (n+3) ≤ err) :
    Predicted p X Y err := by
  let f' (y : Fin r → Cell c f) i := Digit.floor (c+f) (Cell.val (y i))
  exact ⟨f',(HAPI.pi p (fun i x => X x i - f' (Y x) i)).trans
    ((R.cost_sum (by simp) (fun i => (h i).digit_entropy)).trans he)⟩

theorem prove_raw : RawAPI := by
  refine ⟨fun r => ⟨price r, by unfold price; positivity, fun c f => ⟨?_,?_,?_⟩⟩⟩
  · intro A J hJ hA
    obtain ⟨R,-,hr,he⟩ := rate r J hJ
    let p := FinLaw.unif (Word r c f)
    let ha i := (hA i).trans hr
    have h := (close_highTier R p ha rawTier).trans (close_high R p ha id).symm
    exact ⟨fun x => Digit.floor _ (Cell.val x), h.digit_entropy.trans
      ((R.cost_mono (by decide)).trans he.le)⟩
  · intro B J hJ hB
    obtain ⟨R,-,hr,he⟩ := rate r J hJ
    let p := FinLaw.unif (Word r c f)
    let hb i := (hB i).trans hr
    exact raw_predict R p _ _
      (fun i => (close_lowTier R p hb rawTier i).trans
        (close_low R p ⟨0⟩ hb id i).symm)
      ((R.cost_mono (by decide)).trans he.le)

  · intro Ω p X Y
    obtain ⟨R,-,-,he⟩ := rate r 1 le_rfl
    rw [mul_one] at he
    exact raw_predict R p _ _
      (fun i => (close_digit_sub R p _ (fun x => Cell.raw (X x i))
        (fun x => Cell.raw (Y x i))).trans
          (close_cell_sub R p (fun x => X x i) (fun x => Y x i)).symm)
      ((R.cost_mono (by decide)).trans he.le)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tile
