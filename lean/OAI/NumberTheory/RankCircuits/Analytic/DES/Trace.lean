module

public import OAI.NumberTheory.RankCircuits.Place.API
public import OAI.NumberTheory.RankCircuits.Analytic.DES.Wave
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.PNT

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Zeta DirSeries Tally

lemma exp_y (q : PP) : exp q.y = (q.p.val : ℝ)^q.k := by
  rw [PP.y,PNT.logp,exp_nat_mul, exp_log (by exact_mod_cast q.p.property.pos)]

variable (K : Type) [Field K] [NumberField K]

lemma ell_logs (A : Band) : A.ell = log (u A) - log (v A) := by
  rw [Band.ell,u,v,log_inv,log_inv,log_div A.pos'.ne' A.pos.ne']
  cash

omit [NumberField K] in
lemma ramps_zero {x : ℝ} (hx : 1/2 ≤ x) : ramps K x = 0 := by
  rw [ramps]
  refine (tsum_congr (g := fun _ => (0:ℝ)) ?_).trans tsum_zero
  · intro q
    have h : (2 : ℝ) ≤ q.p.val := by exact_mod_cast q.p.property.two_le
    have h' := pow_le_pow_right₀ ((by cash) : 1 ≤ (q.p.val:ℝ)) (show 1 ≤ q.k from q.k_pos)
    rw [exp_neg, exp_y, max_eq_right (by cash), mul_zero]

lemma mu_eq (A : Band) : A.mu = u A - v A := rfl

lemma arch_edge (A : Band) :
    u A * arch 1 (v A / u A) = -2 * A.edge := by
  have hp := up A
  rw [arch_one ⟨div_nonneg (vp A).le hp.le,(div_lt_one hp).mpr (vu A)⟩,
    show 1 - v A / u A = A.mu / u A by cash [mu_eq A],
    log_div (vp A).ne' hp.ne',log_div A.mu_pos.ne' hp.ne']
  change _ = -2 * ((u A * log (u A) - v A * log (v A) - A.mu * log A.mu)/2)
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hp.ne',
    ← mul_assoc (u A), mul_div_cancel₀ _ hp.ne',mu_eq]
  cash

lemma diagonal [IsGalois ℚ K] [IsTotallyComplex K] (A : Band) (hr : A.b ≤ 2*A.a) :
    kernel K A A 0 0 = 2 * d K * A.target K := by
  have half : 1/2 ≤ v A / u A := by
    rw [v,u,inv_div_inv]
    cash [A.pos']
  rw [kernel,zero_div,exp_zero,one_mul,one_mul,shift_zero,
    corners,glass_self K (up A),glass_self K (vp A),glass_symm K (v A) (u A),
    glass_explicit K (vp A) (vu A).le,ramps_zero K half,
    offsetTerm,C,k_complex,Nat.cast_one,div_one,mul_assoc (_ / 2) (u A), arch_edge,
    ← mu_eq,Band.target,ell_logs,show wt K = (d K)⁻¹ from rfl]
  cash [d_pos K,A.mu*(log (u A)-log (v A))]

def wedge (q : PP) (x y : ℝ) := max (exp (-q.y)*x-y) 0

private lemma imax {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (max a b)⁻¹ = min a⁻¹ b⁻¹ := by cash

private lemma imin {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (min a b)⁻¹ = max a⁻¹ b⁻¹ := by cash

lemma corners_wedge (q : PP) (A B : Band) :
    corners A B (wedge q) = -A.overlapMu B (exp q.y) := by
  rw [Band.overlapMu, imax (mul_pos (exp_pos _) A.pos) B.pos,
    imin (mul_pos (exp_pos _) A.pos') B.pos',mul_inv,mul_inv,← exp_neg]
  change _ = - max 0 (min (exp (-q.y)*u A) (u B) - max (exp (-q.y)*v A) (v B))
  have le := mul_lt_mul_of_pos_left (vu A) (exp_pos (-q.y))
  cash (tier := 0) [vu B] unfold [corners,wedge]

def wakes (S : Finset PP) (x y : ℝ) :=
  ∑ q ∈ S, von K q * wedge q x y

omit [NumberField K] in
lemma corners_wakes (c : Cut) (A B : Band) :
    corners A B (wakes K c.rect) = -stubs K c.ps c.js A B := by
  simp only [corners,wakes,stubs,Cut.rect,Finset.sum_product]
  focus_sum; intro p
  focus_sum; intro j
  have e := corners_wedge (p,j) A B
  rw [exp_y] at e
  cash unfold [corners]

variable {x y t : ℝ}

omit [NumberField K] in
lemma wakes_through (hx : 0 < x) (lo : exp (-t) ≤ y/x) :
    wakes K (through t) x y = x * ramps K (y/x) := by
  rw [wakes, ramps_cut K _ _ lo]
  focus_sum
  intro q
  rw [mul_left_comm x, mul_max_of_nonneg _ _ hx.le, mul_zero, mul_sub,
    mul_div_cancel₀ _ hx.ne', wedge,mul_comm x]

omit [NumberField K] in
lemma wakes_rect (R : Finset PP) (hx : 0 < x) (lo : exp (-t) ≤ y/x) :
    x * ramps K (y/x) = wakes K R x y + wakes K (through t \ R) x y := by
  rw [← wakes_through K hx lo,wakes,wakes,wakes,
    ← Finset.sum_union disjoint_sdiff_self_right,Finset.union_sdiff_self_eq_union]
  apply Finset.sum_subset Finset.subset_union_right
  intro q _ hq
  rw [mem_through, not_le] at hq
  have le := (le_div_iff₀ hx).mp ((exp_le_exp.mpr (neg_le_neg hq.le)).trans lo)
  rw [wedge,max_eq_right (sub_nonpos.mpr le),mul_zero]

def bill (S : Finset PP) := ∑ q ∈ S, von K q

omit [NumberField K] in
lemma wakes_sub (S : Finset PP) (x : ℝ) (hy : 0 < y) :
    |wakes K S x y - wakes K S x 0| ≤ bill K S * y := by
  unfold wakes bill
  apply abs_le.mpr
  constructor <;> focus_sum <;> intro q <;> cash [von_nonneg K q] unfold [wedge]

variable (L : Type) [Field L] [NumberField L]

def clean (j : ℝ) : Cut := ⟨(cut j).unram L,(cut j).js⟩

variable [IsGalois ℚ K]

lemma bill_clean :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {j t : ℝ}, 0 ≤ t → t ≤ 2*j →
      bill K (through t \ (clean L j).rect) ≤ C*t := by
  obtain ⟨s,hs⟩ := out_finset (cofinite_unram L)
  refine ⟨s.card * d K,by cash [d_pos K],?_⟩
  intro j t ht le
  have map : ∀ q ∈ through t \ (clean L j).rect, q.p ∈ s := by
    intro q hq
    obtain ⟨q1,q2⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨q3,q4⟩ := Finset.mem_product.mp (cut_yes ((mem_through.mp q1).trans le))
    exact of_not_not fun bad => q2 (Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨q3, hs q.p bad⟩, q4⟩)
  rw [bill, ← Finset.sum_fiberwise_of_maps_to map,mul_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun p _ => von_sum_one K ht p _ (fun q h => ?_)
  obtain ⟨hq,e⟩ := Finset.mem_filter.mp h
  exact ⟨e,mem_through.mp (Finset.mem_sdiff.mp hq).1⟩

def blemish (j t : ℝ) (x y : ℝ) :=
  glass K x y -
    (x-y)*(log y-log x+offsetTerm K) -
    d K / 2 * x * arch (k K) 0 -
    wakes K (clean L j).rect x y -
    wakes K (through t \ (clean L j).rect) x 0

omit [IsGalois ℚ K] in
lemma corners_blemish (A B : Band) (j t : ℝ) :
    corners A B (blemish K L j t) =
      corners A B (glass K) - (pole A B - stubs K ((cut j).unram L) (cut j).js A B) := by
  have h : corners A B (wakes K (clean L j).rect) = -stubs K ((cut j).unram L) (cut j).js A B :=
    corners_wakes K (clean L j) A B
  rw [pole,mu_eq,mu_eq,ell_logs,ell_logs]
  cash unfold [corners,blemish]

omit [IsGalois ℚ K] in
lemma arch_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ {t x y : ℝ}, 0 < y → y ≤ x → exp (-t) ≤ y/x →
      |x*(arch (k K) (y/x)-arch (k K) 0)| ≤ C * y * (1+t) := by
  obtain ⟨C,hc,h⟩ := arch_small (k := k K) (by cash [k_cases K])
  refine ⟨C,hc,?_⟩
  intro t x y hy le lo
  have hx := hy.trans_le le
  have hp := div_pos hy hx
  have h1 := (div_le_one hx).mpr le
  have lg : |log (y/x)| ≤ t := by cash [log_nonpos hp.le h1,(le_log_iff_exp_le hp).mpr lo]

  rw [abs_mul,abs_of_pos hx]
  apply (mul_le_mul_of_nonneg_left (h _ ⟨hp.le,h1⟩) hx.le).trans
  rw [← mul_assoc,mul_left_comm x, mul_div_cancel₀ _ hx.ne']
  cash

lemma blemish_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ {j t x y : ℝ}, 0 ≤ t → t ≤ 2*j →
      0 < y → y ≤ x → exp (-t) ≤ y/x →
      |blemish K L j t x y| ≤ C * y * (1+t) := by
  obtain ⟨A,ha,a⟩ := arch_cost K
  obtain ⟨B,hb,b⟩ := bill_clean K L
  have dpos := d_pos K
  refine ⟨d K / 2 * A + B, by cash, ?_⟩
  intro j t x y ht tj hy le lo
  set S := through t \ (clean L j).rect
  have hbill : bill K S ≤ B * t := b ht tj
  rw [blemish,glass_explicit K hy le,wakes_rect K (clean L j).rect (hy.trans_le le) lo]
  cash [a hy le lo, wakes_sub K S x hy]

def traceDue (A B : Band) (i j : ℝ) :=
  exp (i/2) * exp (j/2) *
    (pole (shift A i) (shift B j) -
      stubs K ((cut j).unram L) (cut j).js (shift A i) (shift B j))

lemma trace_cost (D : ℝ) (hd : 10 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A B : Band} {i j : ℝ}, Shelf D A → Shelf D B →
      0 ≤ i → 2*D^2 ≤ j-i →
      |kernel K A B i j - traceDue K L A B i j| ≤
        C * (exp (-(j-i)/2) * (1+2*(j-i))) := by
  obtain ⟨C,hc,h⟩ := blemish_cost K L
  refine ⟨4*C*D,by cash,?_⟩
  intro A B i j a b hi gap
  let X := shift A i
  let Y := shift B j
  let t := 2*(j-i)
  obtain ⟨xy,lo⟩ := a.far b gap
  have lx : u Y < v X := (inv_lt_inv₀ Y.pos X.pos').mpr xy
  have elo : exp (-t) ≤ v Y / u X := by
    rw [v,u,inv_div_inv]
    simpa [t] using lo
  have hY : u Y ≤ exp (-j)*D := by rw [u_shift]; cash [b.u_le,exp_pos (-j)]
  let r := C * (exp (-j)*D) * (1+t)
  let f := blemish K L j t
  have cost (x y) (xh : x ∈ Set.Icc (v X) (u X)) (yh : y ∈ Set.Icc (v Y) (u Y)) :
      |f x y| ≤ r := by
    have hx := (vp X).trans_le xh.1
    have hy := (vp Y).trans_le yh.1
    refine (h (by cash : 0 ≤ t) (by cash) hy ((yh.2.trans lx.le).trans xh.1) (elo.trans ?_)).trans ?_

    · gcongr

      · exact yh.1
      · exact xh.2
    · cash [yh.2.trans hY]
  have all : |corners X Y f| ≤ 4*r := by
    have x1 := Set.left_mem_Icc.mpr (vu X).le
    have x2 := Set.right_mem_Icc.mpr (vu X).le
    have y1 := Set.left_mem_Icc.mpr (vu Y).le
    have y2 := Set.right_mem_Icc.mpr (vu Y).le
    cash -zeta only [cost _ _ x1 y1,cost _ _ x1 y2,cost _ _ x2 y1,cost _ _ x2 y2] unfold [corners]
  rw [kernel, traceDue, ← mul_sub, ← corners_blemish K L X Y j t]
  have pp := mul_pos (exp_pos (i/2)) (exp_pos (j/2))
  rw [abs_mul,abs_of_pos pp]
  apply (mul_le_mul_of_nonneg_left all pp.le).trans
  rw [show -(j-i)/2 = i/2+j/2 + -j by cash,exp_add,exp_add]
  cash only

lemma decays (C : ℝ) :
    Tendsto (fun r => C * (exp (-r/2) * (1+2*r))) atTop (nhds 0) := by
  have h := ((tendsto_exp_neg_atTop_nhds_zero.add
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 4)).const_mul C).comp
      (tendsto_id.atTop_div_const (by cash : (0:ℝ)<2))
  simp only [Function.comp_def,id_eq,pow_one,mul_zero,add_zero] at h
  apply h.congr
  intro r
  rw [neg_div]
  cash

lemma trace_small (D ε : ℝ) (hd : 10 ≤ D) (he : 0 < ε) :
    ∃ R : ℝ, ∀ {A B : Band} {i j : ℝ}, Shelf D A → Shelf D B →
      0 ≤ i → R ≤ j-i →
      |kernel K A B i j - traceDue K L A B i j| ≤ ε := by
  obtain ⟨C,_,h⟩ := trace_cost K L D hd
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (2*D^2)).and ((decays C).eventually (ge_mem_nhds he)))
  exact ⟨R, fun a b hi g => (h a b hi (hR _ g).1).trans (hR _ g).2⟩

end OAI.NumberTheory.RankCircuits.DES
