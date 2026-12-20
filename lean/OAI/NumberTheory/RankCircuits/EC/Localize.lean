module
public import OAI.NumberTheory.RankCircuits.EC.Atlas
public import OAI.NumberTheory.RankCircuits.EC.RR
public import OAI.NumberTheory.RankCircuits.EC.Fourier
public import OAI.NumberTheory.RankCircuits.EC.Addition

/-!
# Fourier localization via displacement rank
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

/-- Unscaled Fourier kernel, translation difference. -/
def fourier {n : ℕ} [NeZero n] (f : Grid n → ℂ) (k : Grid n) :=
  ∑ x, Grid.chi n x k * f x

namespace Theta

variable (T : Theta) {n : ℕ} [NeZero n]

/-- Displacement-rank bound on Fourier kernel off diagonal. -/
def Localizes (d : ℕ) (f : Grid n → ℂ) : Prop :=
  ∀ p : Pt, ∃ L R : Fin d → Grid n → ℂ, ∀ u v : Grid n, u ≠ v →
    (u-p = 0 ∨ T.x (u-p) ≠ 0) → (v:Pt)-p ≠ 0 →
    (1 - (T.x (u-p))⁻¹ * T.x (v-p)) * fourier f (u-v) =
      ∑ i, L i u * R i v

lemma localizes_const (d) (c : ℂ) : T.Localizes d (fun _ : Grid n ↦ c) := by
  classical
  refine fun _ ↦ ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun u v huv _ _ ↦ ?_⟩
  simp [fourier, ←Finset.sum_mul,(Grid.perfect n).sum_col,sub_ne_zero.mpr huv]

variable {T} {d e : ℕ} {f g : Grid n → ℂ}

lemma Localizes.add (hf : T.Localizes d f) (hg : T.Localizes e g) :
    T.Localizes (d+e) fun x ↦ f x + g x := by
  intro p
  obtain ⟨L,R,h⟩ := hf p
  obtain ⟨L',R',h'⟩ := hg p
  refine ⟨Fin.addCases L L', Fin.addCases R R', fun u v huv hu hv ↦ ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right, ←h u v huv hu hv, ←h' u v huv hu hv,
    fourier,mul_add,Finset.sum_add_distrib]

lemma Localizes.const_mul (hf : T.Localizes d f) (c : ℂ) :
    T.Localizes d fun x ↦ c * f x := by
  intro p
  obtain ⟨L,R,h⟩ := hf p
  refine ⟨fun i u ↦ c * L i u,R,fun u v huv hu hv ↦ ?_⟩
  simp only [mul_assoc c, ←Finset.mul_sum, ←h u v huv hu hv]
  rw [mul_left_comm c]
  congr 1
  unfold fourier
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_left_comm ..)

lemma Localizes.add_const (hf : T.Localizes d f) (c : ℂ) :
    T.Localizes d fun x ↦ f x + c :=
  hf.add (T.localizes_const 0 c)

lemma Localizes.neg (hf : T.Localizes d f) : T.Localizes d fun x ↦ -f x := by
  simpa using hf.const_mul (-1)

lemma Localizes.sub (hf : T.Localizes d f) (hg : T.Localizes e g) :
    T.Localizes (d+e) fun x ↦ f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

variable (T)

lemma X_mul_inv {u} (h : pr u = 0 ∨ T.x (pr u) ≠ 0) :
    T.X u ≠ 0 ∧ T.X u * (T.x (pr u))⁻¹ = T.sigma u ^ 2 := by
  by_cases hu : pr u = 0
  · simp [T.X_period hu,hu,(T.sigma_eq_zero _).mpr hu]
  · simp [T.X_of_ne hu,h.resolve_left hu,hu]

private lemma sec_kernel (z v) :
    T.Sec 2 z (fun u ↦ T.sigma (u+v) * T.psi z (u-v)) := by
  have a := (T.sec_psi v).mul ((T.sec_psi z).translate (-v))
  refine (a.adjust rfl (by simp)).congr fun u ↦ ?_
  rw [one_smul,psi,phase.neg_left,sub_eq_add_neg]; mon_eq

lemma localizes_zeta {p : Pt} (hp : n • p ≠ 0) :
    T.Localizes 2 fun x : Grid n ↦ T.zeta (x+p) := by
  let b := p.up
  let z := n • b
  have hz : pr z ≠ 0 := by simpa [z,b] using hp
  obtain ⟨a,h,_,ih⟩ := T.interpolation z (show (0:ℤ)<2 by norm_num)
  intro q

  let l := fun x : Grid n ↦ ((x:Pt)-q).up
  let G := fun (v : Grid n) u ↦ T.sigma (u+l v) * T.psi z (u-l v)
  let C := -(n : ℂ) / T.sigma z
  refine ⟨fun i u ↦ h i (l u) / T.X (l u),
    fun i v ↦ G v (a i) * C / T.sigma (l v)^2, fun u v huv hu hv ↦ ?_⟩
  have d : pr (l u - l v) = ((u-v:Grid n): Pt) := by simp [l]
  have ff : fourier (fun x : Grid n ↦ T.zeta (x+p)) (u-v) =
      n * T.psi z (l u-l v) / (T.sigma z * T.sigma (l u-l v)) := by
    rw [← T.fourier_zeta _ (sub_ne_zero.mpr huv) d hz]
    simp [fourier,b,add_comm p]
  rw [ff]
  rw [←show pr (l u) = _ from pr_up _,←show pr (l v) = _ from pr_up _]
  obtain ⟨xn,xe⟩ := T.X_mul_inv (u := l u) (by simpa [l])
  have vn : pr (l v) ≠ 0 := by simpa [l]
  have dn : T.sigma (l u-l v) ≠ 0 := by
    rw [Ne,sigma_eq_zero,d]
    exact fun h ↦ sub_ne_zero.mpr huv (Subtype.ext h)
  have disp : 1 - (T.x (pr (l u)))⁻¹ * T.x (pr (l v)) =
      -(T.sigma (l u+l v) * T.sigma (l u-l v)) / (T.X (l u) * T.sigma (l v)^2) := by

    rw [eq_div_iff (by simp [xn,vn]), add_sigma, T.X_of_ne vn, ←xe]
    ring
  rw [disp]
  trans G v (l u) * C / (T.X (l u) * T.sigma (l v)^2)
  · dsimp [G,C]
    rw [neg_div,neg_mul,neg_div,mul_neg,neg_div]
    congr 1
    mon_eq [dn]
  rw [ih (G v) (T.sec_kernel _ _), Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

lemma localizes_pair {a b : Z} (hab : pr a ≠ pr b) (ha : n • pr a ≠ 0) (hb : n • pr b ≠ 0)
    {s : Z → ℂ} (hs : T.Sec 2 (a+b) s) :
    T.Localizes 4 fun x : Grid n ↦ s x.up / (T.psi a x.up * T.psi b x.up) := by
  obtain ⟨c,h⟩ := hs.zeta_pair hab
  let k := s (-a) / T.psi b (-a)
  have e (x : Grid n) : s x.up / (T.psi a x.up * T.psi b x.up) =
      k * (T.zeta (x+pr a) - T.zeta (x+pr b)) + c := by
    have hv (P) (hp : n • P ≠ 0) : pr x.up + P ≠ 0 := by
      rw [Grid.pr_up]; intro he
      rw [eq_neg_of_add_eq_zero_right he,smul_neg,x.val_killed,neg_zero] at hp
      contradiction
    rw [h _ (hv _ ha) (hv _ hb),Grid.pr_up,add_comm c]
  rw [funext e]
  exact (((T.localizes_zeta ha).sub (T.localizes_zeta hb)).const_mul k).add_const c

end Theta

namespace Geo

variable (E : Geo)

lemma Cgeo_one : (1:ℝ) ≤ E.Cgeo := by exact_mod_cast E.Cgeo_pos

variable (g : ℂ ≃+* ℂ)

private lemma dist_scale {P Q} (lt : (2 * (E.Cgeo:ℝ)^3) * ‖E.auto g P‖ < ‖E.auto g Q‖) :
    P ≠ Q ∧ (P = 0 ∨ E.T.x P ≠ 0) ∧ Q ≠ 0 ∧
      ‖g ((E.T.x P)⁻¹ * E.T.x Q)‖ ≤ 1/2 := by
  let C : ℝ := E.Cgeo
  let δ := E.delta (.inf g)
  have c1 : 1 ≤ C := E.Cgeo_one
  have cp : 0 < C := zero_lt_one.trans_le c1
  have lt' : ‖E.auto g P‖ < ‖E.auto g Q‖ :=
    lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) (by
      change 1 ≤ 2*C^3
      exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ c1))) lt
  have qne : Q ≠ 0 := by rintro rfl; simpa using (norm_nonneg _).trans_lt lt'
  refine ⟨ne_of_apply_ne (fun p ↦ ‖E.auto g p‖) lt'.ne,?_⟩
  by_cases pn : P = 0
  · subst P
    exact ⟨.inl rfl,qne,by simp⟩
  let F := fun P ↦ max 1 ‖g (E.T.x P)‖
  have b : 1/C ≤ δ P ^ 2 * F P := (E.x_metric (.inf g) _ pn).1
  have a : δ Q ^ 2 * F Q ≤ C := (E.x_metric (.inf g) _ qne).2

  have pos : 0 < δ P := pos_of_mul_pos_right
    ((norm_pos_iff.mpr ((map_ne_zero_iff _ (E.auto g).injective).mpr pn)).trans_le
      (E.arch_lower g P)) cp.le
  have h : 2*C*δ P < δ Q := by
    apply lt_of_mul_lt_mul_left _ cp.le
    calc
      C * (2*C*δ P) ≤ C * (2*C*(C*‖E.auto g P‖)) := by
        gcongr; exact E.arch_upper g P
      _ = 2*C^3*‖E.auto g P‖ := by ring
      _ < _ := lt.trans_le (E.arch_lower g Q)
  have ff : 4 * F Q ≤ F P := by
    apply le_of_mul_le_mul_left _ (show 0 < C^2*(δ P)^2 by positivity)
    calc
      _ = (2*C*δ P)^2 * F Q := by ring
      _ ≤ δ Q ^ 2 * F Q := by
        have f : 0 ≤ F Q := (le_max_left 1 _).trans' (by norm_num)
        gcongr
      _ ≤ C := a
      _ = C^2 * (1/C) := by field_simp
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left b (sq_nonneg _)
  have fq : 1 ≤ F Q := le_max_left ..
  unfold F at ff
  rw [le_max_iff] at ff
  have fx := ff.resolve_left (by linarith)
  have xn : 0 < ‖g (E.T.x P)‖ := by linarith
  refine ⟨.inr (by simpa using xn),qne,?_⟩
  rw [map_mul,map_inv₀,norm_mul,norm_inv,inv_mul_eq_div,div_le_iff₀ xn]
  linarith [le_max_right (1:ℝ) ‖g (E.T.x Q)‖]

/-- A rank ≤ t*d approximant on any sufficiently separated block.
The Fourier normalization may be chosen arbitrarily. -/
lemma localize {n d : ℕ} [NeZero n] {f : Grid n → ℂ}
    (hf : E.T.Localizes d f) (p : Pt) (t : ℕ) (c : ℂ) :
    ∃ L R : (Fin t × Fin d) → Grid n → ℂ, ∀ u v : Grid n,
      2 * (E.Cgeo : ℝ)^3 * dist (E.auto g u) p < dist (E.auto g v) p →
      ‖c * g (fourier f (u-v)) - ∑ i, L i u * R i v‖ ≤
        (1/2)^t * ‖c * g (fourier f (u-v))‖ := by
  obtain ⟨p,rfl⟩ := (E.auto g).surjective p
  obtain ⟨L,R,h⟩ := hf p
  let x := fun u : Grid n ↦ g ((E.T.x (u-p))⁻¹)
  let y := fun v : Grid n ↦ g (E.T.x (v-p))
  let F := fun u v : Grid n ↦ c * g (fourier f (u-v))
  refine ⟨fun (j,i) u ↦ (x u ^ j.val) * c * g (L i u),
    fun (j,i) v ↦ (y v ^ j.val) * g (R i v), fun u v huv ↦ ?_⟩
  rw [dist_eq_norm,dist_eq_norm,←map_sub,←map_sub] at huv
  obtain ⟨ne,hu,hv,small⟩ := E.dist_scale g huv

  let z := x u * y v
  rw [map_mul] at small
  have key : (1-z) * g (fourier f (u-v)) = ∑ i, g (L i u) * g (R i v) := by
    have a := congrArg g (h u v (by rintro rfl; contradiction) hu hv)
    simp only [map_mul,map_sub,map_one,map_sum] at a
    exact a
  rw [Fintype.sum_prod_type]
  have term (j : Fin t) :
      (∑ i, x u ^ j.val * c * g (L i u) * (y v ^ j.val * g (R i v))) =
      z ^ j.val * (1-z) * F u v := by
    trans z ^ j.val * c * ((1-z) * g (fourier f (u-v)))
    · rw [key,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [z]; ring
    · dsimp [F]; ring
  simp only [term,← Finset.sum_mul]
  have geo : (∑ j : Fin t, z ^ j.val) * (1-z) = 1 - z ^ t := by
    simpa [Finset.sum_range] using geom_sum_mul_neg z t
  change ‖F u v - _‖ ≤ _ * ‖F u v‖
  rw [geo,sub_mul,one_mul,sub_sub_cancel,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) small t) (norm_nonneg _)

end Geo
end OAI.NumberTheory.RankCircuits.EC
