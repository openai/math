module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Sweep

/-!
# Majorization by isolated books

After smoothing by the step window, isolated book sums dominate sweep book
sums. This holds at any prices whose gaps are no greater than sweep gaps.
The proof uses credits indexed by suffixes: the excess of averaged suffix
pressure over suffix sweep demand integral is decreasing.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slide

open Filter Topology MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {G : Game E n}

namespace Sweep

variable (S : Sweep G)

private def credit (j : Fin (n+1)) (x : E) (z : ℝ) :=
  win S.s (fun t => G.K j x (S.tag (z+t))) -
    ∑ i : Fin n, if j ≤ i.castSucc then S.C i x (S.tag z i) else 0

private def fee (j : Fin (n+1)) (x : E) (z : ℝ) (i : Fin n) :=
  -(G.K j x (S.cut z i.succ) - G.K j x (S.cut z i.castSucc)) / S.ℓ -
    if j ≤ i.castSucc then - S.r i x (S.tag z i) else 0

private lemma deriv_credit (j x z) :
    HasDerivAt (S.credit j x) (∑ i, S.fee j x z i) z := by
  simp only [fee, Finset.sum_sub_distrib]
  -- beware nested sub
  unfold credit
  apply HasDerivAt.sub
  · rw [← Finset.sum_div, Finset.sum_neg_distrib, block, neg_sub, div_eq_inv_mul]
    exact win_deriv S.s (f := fun t => G.K j x (S.tag t))
      ((G.kc j x).comp S.tag_cont) z
  · apply HasDerivAt.fun_sum
    intro i _
    split_ifs
    · have h : HasDerivAt (fun z => S.tag z i) 1 z :=
        (hasDerivAt_id' z).const_add _
      simpa only [mul_one] using!
        (S.dC i x (S.tag z i)).comp (h := fun z => S.tag z i) z h
    · exact hasDerivAt_const ..

private lemma anti_credit (j x) : Antitone (S.credit j x) := by
  apply antitone_of_hasDerivAt_nonpos (S.deriv_credit j x)
  intro z
  apply Finset.sum_nonpos
  intro i _
  rw [fee, r_block, neg_div, sub_nonpos]
  have h := div_le_div_of_nonneg_right (G.kstep j x (S.step z i)) S.pos.le
  split_ifs at h ⊢
  · exact neg_le_neg h
  · simpa using neg_le_neg h

private lemma end_credit (x z) : S.credit (Fin.last n) x z = 0 := by
  simp [credit, G.kend, Abacus.zero, not_le.mpr (Fin.castSucc_lt_last _)]


lemma controls_win : Controls (win S.s) (Icc (-S.s) S.s) :=
  controls_of_mono isCompact_Icc (fun _ _ => win_mono S.hs)

lemma Wtag (x z) : Continuous (fun t => G.W x (S.tag (z+t))) :=
  (G.k0 ▸ G.kc 0 x).comp (S.tag_cont.comp (continuous_const.add continuous_id))

private lemma zero_credit (x z) : S.credit 0 x z = 0 := by
  have d (u) : HasDerivAt (S.credit 0 x) 0 u := by
    simpa only [fee,G.k0,r_block,neg_div,Fin.zero_le,↓reduceIte,sub_self,Finset.sum_const_zero] using S.deriv_credit 0 x u
  rw [is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt) (fun u => (d u).deriv)
    z (S.rad x)]
  have e (i) := S.high i x (t := S.tag (S.rad x) i)
    (le_add_of_nonneg_left (S.offset_bounds i).1)
  simp only [credit,G.k0,e,ite_self,Finset.sum_const_zero,sub_zero]
  exact (S.controls_win.congr (S.Wtag ..) (continuous_const (y := 0)) (fun t ht =>
    G.high _ _ (fun i => by
      obtain ⟨a,b⟩ := S.offset_bounds i
      unfold tag rad
      linarith [ht.1]))).trans (win S.s).zero

/-- The sweep calls along a block sum to the window average of pressure. -/
lemma calls_tag (x z) :
    (∑ i, S.C i x (S.tag z i)) = win S.s (fun t => G.W x (S.tag (z+t))) := by
  simpa [credit,G.k0] using (sub_eq_zero.mp (S.zero_credit x z)).symm

lemma av_add (z : ℝ) : win S.s (z + ·) = z := by
  exact ((win S.s).add (fun _ => z) (fun t => t)).trans (by rw [win_const S.hs, win_id, add_zero])

lemma avtag (i x z) :
    win S.s (fun t => G.Y i x - G.m i * S.tag (z+t) i) = G.Y i x - G.m i * S.tag z i := by
  simp only [tag,Abacus.sub,Abacus.mul,Abacus.add,win_const S.hs,S.av_add]

lemma sum_bal (x) (g : Price n) :
    (∑ i, S.bal i x (g i)) = ∑ i, (G.Y i x - G.m i * g i) := by
  let z := -S.rad x - 2*S.k*n
  have lo (i) : S.tag z i ≤ -S.rad x := by
    unfold tag z; linarith [(S.offset_bounds i).2]
  have e : (∑ i, S.C i x (S.tag z i)) = ∑ i, (G.Y i x - G.m i * S.tag z i) := by
    rw [calls_tag]
    calc
      _ = win S.s (fun t => ∑ i, (G.Y i x - G.m i*S.tag (z+t) i)) := by
        refine S.controls_win.congr (S.Wtag ..) (by unfold tag; fun_prop) ?_
        intro t ht
        apply G.low
        intro i
        have b := lo i
        unfold tag rad at *
        linarith [(S.offset_bounds i).1, (S.offset_bounds i).2, ht.2]
      _ = _ := by simp only [Abacus.sum,avtag]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at e
  refine (Finset.sum_congr rfl ?_).trans e
  intro i _
  have h := S.bal_eq i x (S.tag z i)
  rw [bal,S.low _ _ (lo i)] at h
  rw [bal_eq]; linarith only [h]

def cavg (i) (x : E) (t) := win S.s (fun u => (G.H i x).c (t+u))

def pavg (i) (x : E) (t) := win S.s (fun u => (G.H i x).p (t+u))

lemma avg_parity (i x t) :
    S.cavg i x t - S.pavg i x t = G.Y i x - G.m i * t := by
  rw [cavg,pavg,← Abacus.sub]
  simp only [G.parity,Abacus.sub,Abacus.mul,win_const S.hs,S.av_add]

private lemma step_credit (x z) (i : Fin n) :
    S.C i x (S.tag z i) - S.cavg i x (S.tag z i) ≤
      S.credit i.succ x z - S.credit i.castSucc x z := by
  have c (j) : Continuous (fun t => G.K j x (S.tag (z+t))) :=
    (G.kc j x).comp (S.tag_cont.comp (continuous_const.add continuous_id))
  have h : win S.s (fun t => G.K i.castSucc x (S.tag (z+t))) ≤
      S.cavg i x (S.tag z i) + win S.s (fun t => G.K i.succ x (S.tag (z+t))) := by
    rw [cavg,← Abacus.add]
    apply win_mono S.hs (c _) (Continuous.add (by fun_prop) (c _))
    intro t _
    rw [Pi.add_apply, show S.tag z i + t = S.tag (z+t) i from add_assoc ..]
    exact G.knext _ _ _ (S.tag_mono _)
  have split (c : Fin n → ℝ) :
      (∑ j, if i.castSucc ≤ j.castSucc then c j else 0) -
      (∑ j, if i.succ ≤ j.castSucc then c j else 0) = c i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [ite_eq_left le_rfl, ite_eq_right (Fin.castSucc_lt_succ.not_ge),sub_zero]
    · intro j _ hj
      have e : i.castSucc ≤ j.castSucc ↔ i.succ ≤ j.castSucc := by
        change (i:ℕ) ≤ j ↔ (i:ℕ)+1 ≤ j; omega
      simp only [e,sub_self]
    · simp
  unfold credit
  linarith only [h,split (fun j => S.C j x (S.tag z j))]

def Fits (g : Price n) := Antitone (fun i => g i - S.offset i)

lemma major_c (x) {g} (hg : S.Fits g) :
    (∑ i, S.C i x (g i)) ≤ ∑ i, S.cavg i x (g i) := by
  let z i := g i - S.offset i
  let f : Fin (n+1) → ℝ := Fin.lastCases 0 (fun i => S.credit i.castSucc x (z i))
  have f0 : f 0 = 0 := by
    generalize h : (0 : Fin (n+1)) = j
    induction j using Fin.lastCases with
    | last => simp [f]
    | cast i => simp only [f,Fin.lastCases_castSucc]; rw [← h,S.zero_credit]
  rw [← sub_nonpos, ← Finset.sum_sub_distrib,
    show (0:ℝ) = ∑ i : Fin n, (f i.succ - f i.castSucc) by rw [telescope,f0]; simp [f]]
  apply Finset.sum_le_sum
  intro i _
  rw [← show S.tag (z i) i = g i by unfold tag z; ring]
  refine (S.step_credit x (z i) i).trans (sub_le_sub ?_ (by simp [f]))
  generalize h : i.succ = j
  induction j using Fin.lastCases with
  | last => simp [f,S.end_credit]
  | cast j =>
    have hij : i.castSucc ≤ j.castSucc := h ▸ Fin.castSucc_lt_succ.le
    simp only [f,Fin.lastCases_castSucc]
    exact S.anti_credit _ _ (hg (show i ≤ j from hij))

lemma major_p (x) {g} (hg : S.Fits g) :
    (∑ i, S.P i x (g i)) ≤ ∑ i, S.pavg i x (g i) := by
  have e := S.sum_bal x g
  simp_rw [bal, ← avg_parity S, Finset.sum_sub_distrib] at e
  linarith only [e,S.major_c x hg]

lemma fits {g : Price n} (h : ∀ i, |g i| ≤ S.k) : S.Fits g := by
  intro i j hij
  rcases hij.eq_or_lt with rfl|hlt
  · exact le_rfl
  · linarith only [abs_le.mp (h i), abs_le.mp (h j), S.gap hlt]

lemma fits_const (t : ℝ) : S.Fits (fun _ => t) := by
  intro i j hij
  unfold offset
  exact sub_le_sub_left
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (by linarith [S.hk])) _

lemma Fits.add {S : Sweep G} {g} (h : S.Fits g) (t : ℝ) : S.Fits (fun i => g i + t) := by
  intro i j hij
  dsimp only
  linarith only [h hij]

lemma cavg_upper (i x t) : S.cavg i x t ≤ (G.H i x).c (t-S.s) := by
  rw [← win_const S.hs ((G.H i x).c _)]
  exact win_mono S.hs (by fun_prop) continuous_const fun u hu =>
    Book.cmono _ (by linarith [hu.1])

lemma pavg_upper (i x t) : S.pavg i x t ≤ (G.H i x).p (t+S.s) := by
  rw [← win_const S.hs ((G.H i x).p _)]
  exact win_mono S.hs (by fun_prop) continuous_const fun u hu =>
    Book.pmono _ (by linarith [hu.2])

lemma cavg_lower (i x t) : (G.H i x).c (t+S.s) ≤ S.cavg i x t := by
  rw [← win_const S.hs ((G.H i x).c _)]
  exact win_mono S.hs continuous_const (by fun_prop) fun u hu =>
    Book.cmono _ (by linarith [hu.2])

lemma major_tail (x t) :
    (∑ i, (S.C i x t + S.P i x (-t))) ≤ G.tail x (t-S.s) := by
  rw [Finset.sum_add_distrib]
  refine (add_le_add (S.major_c x (S.fits_const t)) (S.major_p x (S.fits_const (-t)))).trans ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Book.tail, zero_add, show 0-(t-S.s) = -t+S.s by ring]
  exact add_le_add (S.cavg_upper ..) (S.pavg_upper ..)

def skew (i : Fin n) (x : E) := S.bal i x 0 - G.Y i x

lemma skew_eq (i x t) :
    S.skew i x = S.C i x t - S.P i x t - (G.Y i x - G.m i*t) := by
  rw [← bal,S.bal_eq]; unfold skew; ring

lemma skew_zero (x) : (∑ i, S.skew i x) = 0 := by
  simpa [skew,Finset.sum_sub_distrib] using sub_eq_zero.mpr (S.sum_bal x (fun _ => 0))

lemma skew_upper (x) (w : Fin n → Prop) [DecidablePred w] :
    (∑ i, if w i then S.skew i x else 0) ≤ G.tail x (S.k-S.s) := by
  let g : Price n := fun i => if w i then -S.k else S.k
  have f : S.Fits g := S.fits (fun i => by simp [g, apply_ite abs,abs_of_nonneg S.hk])
  rw [← sub_nonpos, Game.tail, ← Finset.sum_sub_distrib]
  have h := sub_nonpos.mpr (S.major_c x f)
  rw [← Finset.sum_sub_distrib] at h
  refine le_trans (Finset.sum_le_sum ?_) h
  intro i _
  rw [Book.tail,zero_add,show 0-(S.k-S.s) = -S.k+S.s by ring]
  unfold g
  split_ifs
  · rw [S.skew_eq i x (-S.k), ← S.avg_parity]
    linarith only [S.ppos i x (-S.k), S.pavg_upper i x (-S.k), (G.H i x).cpos (S.k-S.s)]
  · linarith only [S.cpos i x S.k,S.cavg_upper i x S.k,(G.H i x).ppos (-S.k+S.s)]

lemma skew_bound (x i) : |S.skew i x| ≤ G.tail x (S.k-S.s) := by
  refine abs_le.mpr ⟨?_,by simpa using S.skew_upper x (· = i)⟩
  have e : (∑ j, if j ≠ i then S.skew j x else 0) + (∑ j, if j=i then S.skew j x else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl (fun j _ => by by_cases h : j = i <;> simp [h])).trans (S.skew_zero x)
  rw [Finset.sum_ite_eq'] at e
  rw [ite_eq_left (Finset.mem_univ _)] at e
  linarith only [S.skew_upper x (· ≠ i),e]

private lemma calls_lower (i x z) :
    prepay G.m G.Y i x (S.tag z) + S.cavg i x (S.tag z i) ≤
      ∑ j, S.C j x (S.tag z j) := by
  have a : win S.s (fun t => prepay G.m G.Y i x (S.tag (z+t))) =
      prepay G.m G.Y i x (S.tag z) := by
    rw [prepay]
    unfold prepay
    rw [Abacus.sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact S.avtag ..
    · exact Abacus.zero _
  rw [← a,cavg,← Abacus.add,calls_tag]
  refine win_mono S.hs (by unfold tag; fun_prop) (S.Wtag ..) fun t _ => ?_
  rw [show S.tag z i + t = S.tag (z+t) i from add_assoc ..]
  exact G.lower ..

lemma C_lower (i x) {t} (ht : |t| ≤ S.k) :
    S.cavg i x t ≤ S.C i x t + 2*G.tail x (S.k-S.s) := by
  let z := t-S.offset i
  have e : S.tag z i = t := by unfold tag z; ring
  let diff j := if j < i then S.skew j x else 0
  have b (j) : S.C j x (S.tag z j) ≤
      (if j < i then G.Y j x - G.m j * S.tag z j else 0) +
      (if j = i then S.C j x t else 0) + diff j + (S.C j x S.k + S.P j x (-S.k)) := by
    have cp := S.cpos j x S.k
    have pp := S.ppos j x (-S.k)
    unfold diff
    rcases lt_trichotomy j i with h|h|h
    · simp only [ite_eq_left h, ite_eq_right h.ne]
      have lo : S.tag z j ≤ -S.k := by unfold tag z; linarith only [S.gap h,abs_le.mp ht]
      linarith only [cp,S.monoP j x lo,S.skew_eq j x (S.tag z j)]
    · subst j
      rw [e]; simp; linarith
    · simp only [ite_eq_right h.not_gt, ite_eq_right h.ne']
      have hi : S.k ≤ S.tag z j := by unfold tag z; linarith only [S.gap h,abs_le.mp ht]
      linarith only [S.monoC j x hi,pp]
  have a := (S.calls_lower i x z).trans (Finset.sum_le_sum (fun j _ => b j))
  rw [e,prepay,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)] at a
  linarith only [a,show (∑ j, diff j) ≤ _ from S.skew_upper x (· < i), S.major_tail x S.k]

lemma P_lower (i x) {t} (ht : |t| ≤ S.k) :
    S.pavg i x t ≤ S.P i x t + 3*G.tail x (S.k-S.s) := by
  linarith only [S.C_lower i x ht, S.avg_parity i x t, abs_le.mp (S.skew_bound x i),
    S.skew_eq i x t]

lemma cavg_diff (i x t) : (G.H i x).c t ≤ S.cavg i x t + G.m i*S.s := by
  have pm := (G.H i x).pmono (le_add_of_nonneg_right (a := t) S.hs.le)
  rw [G.put_eq, G.put_eq] at pm
  linarith only [pm,S.cavg_lower i x t]

lemma pavg_diff (i x t) : (G.H i x).p t ≤ S.pavg i x t + G.m i*S.s := by
  linarith only [G.parity i x t,S.avg_parity i x t,S.cavg_diff i x t]

lemma cost_lower (i x) {R} (hr : 0 ≤ R) (h : R ≤ S.k) :
    (G.H i x).half 0 R - R*(5*G.tail x (S.k-S.s) + 2*G.m i*S.s) ≤ S.cost i x 0 0 := by
  have h₁ : intg 0 R (G.H i x).c ≤ intg 0 R
      (fun t => S.C i x t + (2*G.tail x (S.k-S.s) + G.m i*S.s)) := by
    apply intg_mono hr (Book.cc _) (by fun_prop)
    intro t ht
    have a : |t| ≤ S.k := (abs_of_nonneg ht.1).trans_le (ht.2.trans h)
    linarith only [S.C_lower i x a,S.cavg_diff i x t]
  have h₂ : intg (-R) 0 (G.H i x).p ≤ intg (-R) 0
      (fun t => S.P i x t + (3*G.tail x (S.k-S.s) + G.m i*S.s)) := by
    apply intg_mono (neg_nonpos.mpr hr) (Book.pc _) (by fun_prop)
    intro t ht
    have a : |t| ≤ S.k := by rw [abs_of_nonpos ht.2]; linarith [ht.1]
    linarith only [S.P_lower i x a,S.pavg_diff i x t]
  rw [Abacus.add,intg_const] at h₁ h₂
  rw [Book.half_eq,zero_add,zero_sub]
  have tr := S.trunc i x 0 0 R (-R)
  rw [zero_add, sub_zero] at tr
  linarith only [tr,h₁,h₂]

lemma cost_crude (x) :
    ∑ i, S.cost i x 0 0 ≤ S.rad x * G.tail x (-S.s) := by
  have c (i) : S.cost i x 0 0 ≤ S.rad x * (S.C i x 0 + S.P i x 0) := by
    have e₁ := intg_mono (S.rad_nonneg x)
      (show Continuous (S.C i x) by fun_prop) continuous_const (fun t h => S.monoC i x h.1)
    have e₂ := intg_mono (neg_nonpos.mpr (S.rad_nonneg x))
      (show Continuous (S.P i x) by fun_prop) continuous_const (fun t h => S.monoP i x h.2)
    rw [intg_const] at e₁ e₂
    rw [cost_zero,left,right]
    linarith only [e₁,e₂]
  refine (Finset.sum_le_sum fun i _ => c i).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (by simpa using S.major_tail x 0) (S.rad_nonneg x)

/-- Sharp aggregate upper bound if the inner step radius is dropped. -/
lemma cost_upper (x) {g} (hg : S.Fits g) :
    ∃ R : ℝ, 0 ≤ R ∧ ∑ i, S.cost i x (g i) S.s ≤ ∑ i, (G.H i x).half (g i) R := by
  obtain ⟨R,hR,far⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (eventually_all.mpr fun i => eventually_ge_atTop (S.rad x + |g i|))).exists
  have h (i) : S.cost i x (g i) S.s = intg 0 R
      (fun t => S.C i x (g i+S.s+t) + S.P i x (g i-S.s-t)) := by
    rw [cost,Abacus.add,intg_translate 0 R (by fun_prop),add_zero]
    congr 1
    · exact S.right_eq _ _ _ _ (by linarith [far i,neg_le_abs (g i), S.hs])
    · have e := intg_reflect 0 R (f := fun t => S.P i x (g i-S.s+t)) (by fun_prop)
      rw [neg_zero,intg_translate _ _ (by fun_prop),add_zero] at e
      exact (S.left_eq i x _ (g i-S.s + -R)
        (by linarith [far i,le_abs_self (g i), S.hs])).trans e.symm
  refine ⟨R,hR,?_⟩
  simp only [h,Book.half]
  unfold Book.tail
  rw [← Abacus.sum, ← Abacus.sum]
  apply intg_mono hR (by fun_prop) (by fun_prop)
  intro t _
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  apply add_le_add
  · refine (S.major_c x ((hg.add S.s).add t)).trans (Finset.sum_le_sum ?_)
    intro i _
    have e := S.cavg_upper i x (g i+S.s+t)
    rwa [show g i+S.s+t-S.s = g i+t by ring] at e
  · refine (S.major_p x ((hg.add (-S.s)).add (-t))).trans (Finset.sum_le_sum ?_)
    intro i _
    have e := S.pavg_upper i x (g i-S.s-t)
    rw [show g i-S.s-t+S.s = g i-t by ring] at e
    exact e
