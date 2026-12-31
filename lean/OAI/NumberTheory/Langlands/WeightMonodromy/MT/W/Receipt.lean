module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.TapeSpend

/-!
# Receiving a full signal at low nodes

Full means no radial cutoff. A large enough cutoff is an equivalent
presentation at any larger cutoff by monotonicity and exact grade.

If the profile fits the stack budget then the signal is blind to the
kernel of reduction to low precision. This step may require passing
through still bigger nodes; there we divide leading coordinates by
a common Teichmuller token whose expenditure covers all energy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open ArithmeticGeometry.Langlands

open EN

open Analysis.Langlands.Square Filter

variable {p : ℕ} [Fact p.Prime]
variable {f g : Image} {l : ℕ} {A D : Node p}

def purse (A : Node p) (l) := A.n * stackBudget p l

abbrev Cap (A : Node p) (l : ℕ) := Fits .base A.s.width (purse A l)

abbrev scene (p : ℕ) {l : ℕ} (f : Image) (i : Fin l) := spread p i f

def coins (A : Node p) (l : ℕ) := ((A.n:ℝ) * p) / (p:ℝ)^l

lemma coins_nonneg (A : Node p) (l) : 0 ≤ coins A l := by unfold coins; positivity

lemma purse_eq (A : Node p) (l) : purse A l = coins A l * Real.log p := by
  unfold purse coins stackBudget; ring

lemma purse_nonneg (A : Node p) (l) : 0 ≤ purse A l := by
  rw [purse_eq]; exact mul_nonneg (coins_nonneg ..) (logp p).le

lemma edge_cap (h : Edge A D) (hf : Cap A l f) : Cap D l f :=
  hf.mono h.width (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.le) (stackBudget_pos ..).le)

lemma coins_le (A : Node p) (i : Fin l) :
    (p:ℝ)^i.val * coins A l ≤ A.n := by
  have hp := (Nat.Prime.pos Fact.out : 0 < p)
  rw [coins,← mul_div_assoc,div_le_iff₀ (by positivity),
    mul_left_comm,← pow_succ]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (Nat.one_le_cast.mpr hp) i.isLt) (Nat.cast_nonneg _)

lemma cap_fit (hf : Cap A l f) (i : Fin l) :
    OFit .base A.s (scene p f i) := by
  have hp := (Nat.Prime.pos Fact.out : 0 < p)
  refine (hf.slide _).mono le_rfl ?_
  rw [Real.exp_neg,div_inv_eq_mul,Real.exp_nat_mul,Real.exp_log (by positivity),
    purse_eq,mul_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coins_le ..) (logp p).le

lemma find_coin (A : Node p) (l : ℕ) : ∃ c : Whole p, Depth p c (coins A l) := by
  have hp := (Nat.Prime.pos Fact.out : 0 < p)
  have v : Depth p (p : Cp p) 1 := by
    have : Depth p ((p : Whole p) : Cp p) 1 := Ball.depth_prime
    push_cast at this
    exact this
  obtain ⟨x,e⟩ := IsAlgClosed.exists_pow_nat_eq ((p : Cp p)^(A.n*p)) (pow_pos hp l)
  obtain ⟨d,h⟩ := exists_depth p (show x ≠ 0 by
    intro he
    rw [he,zero_pow (by positivity)] at e
    exact (pow_ne_zero _ v.ne_zero) e.symm)
  have k := h.pow (p^l)
  rw [e] at k
  have r := k.unique (v.pow (A.n*p))
  rw [Nat.cast_pow,Nat.cast_mul,mul_one] at r
  have dx : d = coins A l := (eq_div_iff (by positivity)).mpr (by rwa [mul_comm])
  subst d
  exact ⟨⟨x,deep_zero_iff.mp (h.deep.mono (coins_nonneg ..))⟩,h⟩

private lemma divided {x y : Whole p} {d} (hx : Deep p x d) (hy : Depth p y d) :
    ∃ z, x = y*z := by
  have h : Depth p (y : Cp p) d := hy
  have k : ‖(x : Cp p)/(y : Cp p)‖ ≤ 1 := by
    rw [norm_div,h.norm_eq]
    exact div_le_one_of_le₀ hx (pRad_nonneg ..)
  exact ⟨⟨_,k⟩,Subtype.ext (mul_div_cancel₀ _ h.ne_zero).symm⟩

private lemma ev_div (l : ℕ) (e : Edge A D) :
    ∀ᶠ U in big p, ∀ t : Edge D U,
      ∃ a, Val U a (coins A l) ∧ ∀ y : Stack p l D.s, e.SRel 0 y →
        ∃ z, t.SRel y (token l a z) := by
  obtain ⟨c,hc⟩ := find_coin A l
  have h (i : Fin l) (b) (k : e.Rel 0 b) :
      ∃ z, D.s.lift b = c^(p^i.val) * z := by
    have u : Ball.proj p A.n (D.s.lift b) = 0 := by
      rw [← Ball.reduce_proj p e.le,D.s.proj_lift,← k,map_zero]
    exact divided ((Ball.deep u).mono (by rw [Nat.cast_pow]; exact coins_le ..)) (hc.pow _)
  classical
  choose! z hz using h
  filter_upwards [ev_mem c,eventually_all.mpr
    (fun i => eventually_all.mpr (fun b => ev_mem (z i b)))] with U ca v t
  choose w hw using v
  obtain ⟨a,ha⟩ := ca
  refine ⟨a,⟨_,ha,hc⟩,fun y k => ⟨Stack.mk p (fun i => w i (y.coeff i)),fun i => ?_⟩⟩
  have b := k i
  rw [Stack.coeff_zero] at b
  change t.Rel _ ((Stack.teich p l a * _).coeff i)
  rw [Stack.coeff_teich_mul,Stack.coeff_mk,Edge.Rel,map_mul,map_pow,← ha,← hw,
    ← map_pow,← map_mul,Ball.reduce_proj,← hz _ _ b,D.s.proj_lift]

def CompleteFilm (p : ℕ) (l : ℕ) (R : ℝ) (f : Image) :=
  ∀ i : Fin l, film p R f i =ᵐ[rays] scene p f i

omit [Fact p.Prime] in
lemma complete (p : ℕ) (l) (hf : Frame f) :
    ∀ᶠ R in atTop, CompleteFilm p l R f := by
  refine eventually_all.mpr fun i => ?_
  have hs : Frame (scene p f i) := hf.slide _
  obtain ⟨a,_,h⟩ := hs.support
  filter_upwards [eventually_ge_atTop (Real.exp (-a))] with R hR
  filter_upwards [h,hs.nonneg] with x u v
  rw [film,lit_apply,max_eq_left v]
  split
  · rfl
  rename_i w
  exact (not_ne_iff.mp fun k => w ((Real.exp_le_exp.mpr (neg_le_neg (u k).1)).trans hR)).symm

variable {B : Bank} [Basis B] {H : Hub B p} {P : Plate B A l}

lemma sheet_zero {g} (h : Sheet H A g P) (k : ∀ i, g i =ᵐ[rays] 0) : P = floorQ := by
  apply Eq.symm
  refine em_eq_of_rk h.floor ?_
  simpa [rk_floor] using (h.congr k).rank.le

omit [Fact p.Prime] in
lemma film_zero {f} (h : f =ᵐ[rays] 0) (p) (R) (i : Fin l) :
    film p R f i =ᵐ[rays] 0 := by simpa [lit_zero] using lit_congr p h R i

namespace Hub

variable (H) {R S : ℝ}

lemma tape_kill (hr : 0 < R) (hf : Tent f) (cf : Cap A l f) :
    ∀ᶠ D in big p, ∀ e : Edge A D, Kills e (H.tape l R f D) := by
  have n := coins_nonneg A l
  have h := cf.energy rfl
  rw [purse_eq] at h
  have g := (H.good l hr (hf.fade (mul_nonneg n (logp p).le))).signal
  filter_upwards [(H.good l hr hf).signal.hears] with D v e
  obtain ⟨U,t,F,c,s,k⟩ := ((ev_edge D).and (v.falls.and
    ((ev_div l e).and ((H.tape_spend l hr hf n).and g.sheet)))).exists
  obtain ⟨a,ha,i⟩ := c t
  classical
  choose! z hz using i
  intro m y hy hey
  refine F t m hy (s a ha m (x := z ∘ y) ?_) (fun j => hz _ (hey j))
  rw [sheet_zero k (film_zero h.fade_eq _ _)]
  exact hy.anchor_post (pile p l U.s) z

lemma complete_eq (hf : Tent f) (hr : 0 < R) (c : CompleteFilm p l R f)
    (hs : 0 < S) (d : CompleteFilm p l S f) :
    ∀ᶠ A in big p, H.tape l R f A = H.tape l S f A := by
  filter_upwards [((H.good l hr hf).signal.congr c).sheet,
    ((H.good l hs hf).signal.congr d).sheet,
    eventually_imp_distrib_left.mpr (H.tape_cut l hr hf (S := S)),
    eventually_imp_distrib_left.mpr (H.tape_cut l hs hf (S := R))] with A a b i j
  rcases le_total R S with k|k
  · exact a.eq b (i k)
  · exact (b.eq a (j k)).symm

def Receives (A : Node p) (l : ℕ) (f : Image) (P : Plate B A l) : Prop :=
  ∀ R, 0 < R → CompleteFilm p l R f →
    Hears H (scene p f) (H.tape l R f) A P

def showTent (A : Node p) (l : ℕ) (f : Image) := Classical.epsilon (H.Receives A l f)

variable {H}

end Hub

structure ProperTent (A : Node p) (l) (f : Image) : Prop where
  tent : Tent f
  cap : Cap A l f

namespace Hub
variable (H)

lemma receives (hf : ProperTent A l f) : H.Receives A l f (H.showTent A l f) := by
  suffices ∃ P, H.Receives A l f P from Classical.epsilon_spec this
  obtain ⟨R,r,c⟩ := ((eventually_gt_atTop 0).and (complete p l hf.cap.toFrame)).exists
  obtain ⟨P,h⟩ := ((H.good l r hf.tent).signal.congr c).descend
    (cap_fit hf.cap) (H.tape_kill r hf.tent hf.cap)
  refine ⟨P,fun S s d => ?_⟩
  have e := H.complete_eq hf.tent r c s d
  exact ⟨h.sheet,(e.and h.rises).mono (fun _ ⟨eq,k⟩ => eq ▸ k),
    (e.and h.falls).mono (fun _ ⟨eq,k⟩ => eq ▸ k)⟩

lemma hears (hf : ProperTent A l f) :
    ∀ᶠ R in atTop, Hears H (scene p f) (H.tape l R f) A (H.showTent A l f) :=
  ((eventually_gt_atTop 0).and (complete p l hf.cap.toFrame)).mono fun _ ⟨r,c⟩ =>
    H.receives hf _ r c

lemma sheet (hf : ProperTent A l f) : Sheet H A (scene p f) (H.showTent A l f) :=
  (H.hears hf).exists.choose_spec.sheet

end Hub
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
