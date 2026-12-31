module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Sweep

/-!
# Grid averaging after transfer

Wrap a grid of sweep blocks through one period. This turns a sum of
step income rates into integrals in each grade price. Also, a derivative
in the price direction can now be evaluated by parts. At that point
one can remove smoothing in the price direction by continuity.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slide

open Filter Topology MeasureTheory Set

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure Plan (E : Type*) (n : ℕ) where
  g : Price n
  a : Price n
  u : Fin n → E
  w : E
  lam : ℝ
  hlam : 0 < lam
  T : ℝ
  hT : 0 ≤ T

namespace Plan

variable (p : Plan E n)

/-- Strike, flat on an inner price interval. -/
def hit (i) (t : ℝ) :=
  p.a i + p.lam *
    (max (t-(p.g i + p.T)) 0 + min (t-(p.g i - p.T)) 0)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[fun_prop] lemma hit_cont (i) : Continuous (p.hit i) := by unfold hit; fun_prop

def vel (i) (t : ℝ) := p.u i + (t-p.g i) • p.w

def rent (G : Game E n) (i) (t) := G.D (p.vel i t)

def slope (G : Game E n) (i) (t) :=
  G.D.cross (p.u i) p.w + 2*G.D p.w*(t-p.g i)

@[fun_prop] lemma slope_cont (G : Game E n) (i) : Continuous (p.slope G i) := by
  unfold slope; fun_prop

@[fun_prop] lemma rent_cont (G : Game E n) (i) : Continuous (p.rent G i) := by
  unfold rent vel; fun_prop

lemma rent_deriv (G : Game E n) (i t) : HasDerivAt (p.rent G i) (p.slope G i t) t := by
  simpa only [mul_one] using! (G.D.deriv (p.u i) p.w (t-p.g i)).comp
    (h := fun y => y - p.g i) t ((hasDerivAt_id' t).sub_const (p.g i))

end Plan

namespace Sweep

variable {G : Game E n} (S : Sweep G) (p : Plan E n) {N : ℕ}

/-- Penalty rate at step. -/
def tax (i : Fin n) (x t) :=
  G.P x (S.cut (t-S.offset i) i.castSucc) (S.cut (t-S.offset i) i.succ) i S.ℓ / S.ℓ

/-- Flow, incorporating the integration-by-parts bulk term.
Allow a spatial offset in price for smoothing. -/
def flow (i : Fin n) (x : E) (t r : ℝ) :=
  (p.hit i t + p.slope G i t)*S.r i x r + (G.V i).c (p.hit i t) - S.tax i x r

variable {X : Type*} [TopologicalSpace X]

@[fun_prop]
lemma tax_cont (i) {f : X → E} {t : X → ℝ}
    (hf : Continuous f) (ht : Continuous t) :
    Continuous (fun y => S.tax i (f y) (t y)) :=
  (G.penalty_cont hf (S.cut_cont (ht.sub continuous_const) _)
    (S.cut_cont (ht.sub continuous_const) _)
    (fun _ => S.cut_mono ..) (fun _ => S.cut_mono ..) i S.pos).div_const _

@[fun_prop]
lemma flow_cont (i) {f : X → E} {t r : X → ℝ}
    (hf : Continuous f) (ht : Continuous t) (hr : Continuous r) :
    Continuous (fun y => S.flow p i (f y) (t y) (r y)) := by
  have := (G.V i).cc
  unfold flow; fun_prop

/-- Block center when grid opens at a (lower endpoint). -/
def center (a : ℝ) (j : Fin N) := a + S.ℓ*j.val + S.s

private lemma route (a : ℝ) (N : ℕ) :
    Route (S.tag (a+S.ℓ*N)) (S.tag a)
      (fun d : Fin N × Fin n => S.cut (S.center a d.1) d.2.castSucc)
      (fun d => S.cut (S.center a d.1) d.2.succ)
      Prod.snd (fun _ => S.ℓ) := by
  refine ⟨S.tag_mono _, S.tag_mono _, fun _ => S.cut_mono ..,
    fun _ => S.cut_mono .., fun _ => S.pos, ?_, ?_⟩
  · rintro ⟨j,i⟩ k
    have h := S.step (S.center a j) i
    change S.cut (S.center a j) i.castSucc k = S.cut (S.center a j) i.succ k +
      if k = i then S.ℓ else 0
    split_ifs with e
    · subst k; exact h.at_i
    · rw [add_zero]; exact h.elsewhere _ e
  · intro f
    rw [Fintype.sum_prod_type]
    have t := telescope (fun j : Fin (N+1) => -f (S.tag (a + S.ℓ*j.val)))
    rw [Fin.val_last,Fin.val_zero,Nat.cast_zero,mul_zero,add_zero,neg_sub_neg] at t
    refine (Finset.sum_congr rfl ?_).trans t
    intro j _
    dsimp only
    rw [block,neg_sub_neg,Fin.val_castSucc,Fin.val_succ]
    have hi : S.center a j + S.s = a + S.ℓ*(↑(j.val+1 : ℕ) : ℝ) := by
      unfold center ℓ; push_cast; ring
    rw [hi,center,add_sub_cancel_right]

private lemma tile {f : ℝ → ℝ} (hf : Continuous f) (N) (i : Fin n) (a : ℝ) :
    win S.s (fun u => ∑ j : Fin N, S.ℓ * f (S.tag (S.center (a+u) j) i)) =
      intg (S.tag a i) (S.tag (a+S.ℓ*N) i) f := by
  let b (j : Fin (N+1)) := S.tag (a+S.ℓ*j.val) i
  have h (j : Fin N) : win S.s (fun u => S.ℓ * f (S.tag (S.center (a+u) j) i)) =
      intg (b j.castSucc) (b j.succ) f := by
    have e (u) : S.tag (S.center (a+u) j) i = b j.castSucc + S.s + u := by
      simp only [b,center,tag,Fin.val_castSucc]; ring
    simp only [e]
    rw [Abacus.mul, win_eq, show 2*S.s = S.ℓ from rfl, mul_inv_cancel_left₀ S.pos.ne',
      intg_translate _ _ hf, add_neg_cancel_right]
    have : b j.castSucc + S.s + S.s = b j.succ := by
      simp only [b,tag,ℓ,Fin.val_castSucc,Fin.val_succ]; push_cast; ring
    rw [this]
  rw [Abacus.sum]
  simp only [h]
  simpa only [b,Fin.val_zero,Nat.cast_zero,mul_zero,add_zero] using!
    telescope (fun j => primitive (b j) f)

variable (m : Mist (E × ℝ)) (x : E)

def slice (δ : ℝ) (i : Fin n) (t : ℝ) (z : E × ℝ) :=
  S.r i (x+z.1) (t+δ*z.2)

def regular (δ : ℝ) (i : Fin n) (t : ℝ) :=
  m.av (fun z => S.flow p i (x+z.1) t (t+δ*z.2)) -
    m.d (p.u i,0) (S.slice x δ i t) -
    m.d (p.w,0) (fun z => (t-p.g i)*S.slice x δ i t z)

def edge (δ : ℝ) (i : Fin n) (t : ℝ) :=
  p.rent G i t * m.av (S.slice x δ i t)

def flux (δ : ℝ) (i : Fin n) (t : ℝ) :=
  p.slope G i t * m.av (S.slice x δ i t) +
    p.rent G i t * m.d (0,δ⁻¹) (S.slice x δ i t)

@[fun_prop]
lemma cont_regular {δ t : X → ℝ} (i)
    (hd : Continuous δ) (ht : Continuous t) :
    Continuous (fun z => S.regular p m x (δ z) i (t z)) := by
  unfold regular slice
  fun_prop

@[fun_prop]
lemma cont_edge {δ t : X → ℝ} (i)
    (hd : Continuous δ) (ht : Continuous t) :
    Continuous (fun z => S.edge p m x (δ z) i (t z)) := by
  unfold edge slice
  fun_prop

lemma cont_flux (δ i) : Continuous (S.flux p m x δ i) := by
  unfold flux slice
  fun_prop

private lemma dedge {δ : ℝ} (hd : δ ≠ 0) (i t) :
    HasDerivAt (S.edge p m x δ i) (S.flux p m x δ i t) t := by
  refine (p.rent_deriv G i t).mul (m.deriv_at (f := S.slice x δ i) t
    (by unfold slice; fun_prop) (0,δ⁻¹) ?_)
  intro b z
  simp only [slice, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
    add_zero, smul_eq_mul]
  rw [show t+b+δ*z.2 = t+δ*(z.2+b*δ⁻¹) by field_simp; ring]

/-- Accounting identity at a single step. -/
private lemma accounting (δ b : ℝ) (i : Fin n) (t) (et : t = S.tag b i) :
    m.av (fun z => p.hit i t * diff x δ G.W (S.cut b i.castSucc) (S.cut b i.succ) z +
        S.ℓ * (G.V i).c (p.hit i t) -
        G.P (x+z.1) (shift (S.cut b i.castSucc) (δ*z.2))
          (shift (S.cut b i.succ) (δ*z.2)) i S.ℓ) -
      m.d (p.vel i t, G.D (p.vel i t)/δ) (diff x δ G.W (S.cut b i.castSucc) (S.cut b i.succ)) =
      S.ℓ * (S.regular p m x δ i t - S.flux p m x δ i t) := by
  have tag (z : E × ℝ) : t+δ*z.2 - S.offset i = b + δ*z.2 := by rw [et,Sweep.tag]; ring
  have ef : diff x δ G.W (S.cut b i.castSucc) (S.cut b i.succ) =
      fun z => S.ℓ * S.slice x δ i t z := by
    funext z
    rw [diff,shift_cut,shift_cut,slice,r,tag,mul_div_cancel₀ _ S.pos.ne']
  have ep (z : E × ℝ) :
      G.P (x+z.1) (shift (S.cut b i.castSucc) (δ*z.2))
          (shift (S.cut b i.succ) (δ*z.2)) i S.ℓ =
        S.ℓ * S.tax i (x+z.1) (t+δ*z.2) := by
    rw [shift_cut,shift_cut,tax,tag,mul_div_cancel₀ _ S.pos.ne']
  have ev : (p.vel i t, G.D (p.vel i t)/δ) =
      (p.u i,(0:ℝ)) + (t-p.g i) • (p.w,0) + (p.rent G i t) • ((0:E),δ⁻¹) := by
    ext <;> simp [div_eq_mul_inv, Plan.vel, Plan.rent]
  rw [ef,ev,m.d_add,m.d_add,m.d_smul,m.d_smul]
  unfold regular flux flow slice
  simp only [ep,Abacus.sub,Abacus.add,Abacus.mul]
  ring

private lemma finite_grid (a) (N : ℕ) {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1)
    (lo : ∀ z ∈ closedBall (0:E × ℝ) m.r, ∀ i,
      S.tag a i + δ*z.2 ≤ -(G.B * ‖x+z.1‖^2 + 1))
    (hi : ∀ z ∈ closedBall (0:E × ℝ) m.r, ∀ i,
      G.B * ‖x+z.1‖^2 + 1 ≤ S.tag (a+S.ℓ*N) i + δ*z.2) :
    m.av (fun z => G.e (x+z.1)) ≤
      ∑ i, ((S.tag a i + δ*m.av Prod.snd) * G.y i +
        ∑ j : Fin N, S.ℓ *
          (S.regular p m x δ i (S.tag (S.center a j) i) -
            S.flux p m x δ i (S.tag (S.center a j) i))) := by
  let t (d : Fin N × Fin n) := S.tag (S.center a d.1) d.2
  have cs (b) (j) : Continuous (fun z : E × ℝ => shift (S.cut b j) (δ*z.2)) :=
    (cont_shift _).comp (continuous_const.mul continuous_snd)
  have h := G.cert.smooth (G.e.cont continuous_id) (S.route a N) m hd hd1 x
    (fun d => p.vel d.2 (t d)) (fun d => p.hit d.2 (t d)) hi lo
    (fun d => G.penalty_cont (continuous_const.add continuous_fst) (cs ..) (cs ..)
      (fun _ => mono_shift (S.cut_mono ..) _) (fun _ => mono_shift (S.cut_mono ..) _) _ S.pos)
  rw [Abacus.sub,Abacus.sum,sub_le_iff_le_add', Fintype.sum_prod_type,
    Finset.sum_comm, ← Finset.sum_add_distrib] at h
  refine h.trans_eq (Finset.sum_congr rfl (fun i _ => ?_))
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl (fun j _ =>
    S.accounting p m x _ (S.center a j) i _ rfl))
  simp only [shift,Abacus.mul',Abacus.add,m.const,Abacus.mul]

/-- Endpoints include the full integration ranges, with margins. -/
structure Deep (l h : Price n) : Prop where
  bot (i) : l i ≤ p.g i - p.T
  top (i) : p.g i + p.T ≤ h i
  low (i) (w : E) : dist w x ≤ m.r → l i ≤ -(S.rad w + m.r + 1)
  high (i) (w : E) : dist w x ≤ m.r → S.rad w + m.r + 1 ≤ h i

private lemma exists_deep : ∃ (a : ℝ) (N : ℕ),
    S.Deep p m x (S.tag a) (S.tag (a+S.ℓ*N)) := by
  let b := G.B*(m.r + ‖x‖)^2 + S.s + 2*S.k*n + m.r+1
  have bound w (hw : dist w x ≤ m.r) : S.rad w + m.r+1 ≤ b := by
    have h : ‖w‖ ≤ m.r + ‖x‖ := by rw [dist_eq_norm] at hw; linarith [norm_sub_norm_le w x]
    unfold rad b
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) G.hB
    linarith
  obtain ⟨a,ha⟩ := (eventually_all.mpr fun i => (eventually_le_atBot
    (p.g i - p.T - S.offset i)).and (eventually_le_atBot (-b-S.offset i))).exists
  have ht : Tendsto (fun N : ℕ => a+S.ℓ*N) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop S.pos)
  obtain ⟨N,hN⟩ := (ht.eventually (eventually_all.mpr fun i => (eventually_ge_atTop
    (p.g i+p.T-S.offset i)).and (eventually_ge_atTop (b-S.offset i)))).exists
  refine ⟨a,N,⟨fun i => ?_, fun i => ?_,fun i w hw => ?_,fun i w hw => ?_⟩⟩
  · unfold tag; linarith only [(ha i).1]
  · unfold tag; linarith only [(hN i).1]
  · unfold tag; linarith only [(ha i).2,bound w hw]
  · unfold tag; linarith only [(hN i).2,bound w hw]

private lemma averaged (a : ℝ) (N : ℕ) {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1)
    (deep : S.Deep p m x (S.tag a) (S.tag (a+S.ℓ*N))) :
    m.av (fun z => G.e (x+z.1)) ≤
      ∑ i, ((S.tag a i + δ*m.av Prod.snd)*G.y i +
        (intg (S.tag a i) (S.tag (a+S.ℓ*N) i) (S.regular p m x δ i) -
          (S.edge p m x δ i (S.tag (a+S.ℓ*N) i) - S.edge p m x δ i (S.tag a i)))) := by
  let f i t := S.regular p m x δ i t - S.flux p m x δ i t
  have cf (i) : Continuous (f i) :=
    (S.cont_regular _ _ _ _ continuous_const continuous_id).sub (S.cont_flux ..)
  let pay i u := (S.tag (a+u) i + δ*m.av Prod.snd)*G.y i +
    ∑ j : Fin N, S.ℓ * f i (S.tag (S.center (a+u) j) i)
  have cp (i) : Continuous (pay i) := by
    unfold pay tag center
    fun_prop
  have avg : m.av (fun z => G.e (x+z.1)) ≤ win S.s (fun u => ∑ i, pay i u) := by
    rw [← win_const S.hs (m.av _)]
    refine win_mono S.hs continuous_const (by fun_prop) fun u hu => ?_
    have b : 0 ≤ 2*S.k*n := by have := S.hk; positivity
    have fst (z : E × ℝ) (hz : z ∈ closedBall 0 m.r) : dist (x+z.1) x ≤ m.r := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact (pair_fst z).trans (by simpa using hz)
    have snd (z : E × ℝ) (hz : z ∈ closedBall 0 m.r) : |δ*z.2| ≤ m.r :=
      (pair_snd z ((abs_of_pos hd).trans_le hd1)).trans (by simpa using hz)
    refine S.finite_grid p m x (a+u) N hd hd1 (fun z hz i => ?_) (fun z hz i => ?_)
    · have h := deep.low i _ (fst z hz)
      unfold tag rad at h; unfold tag
      linarith only [h,hu.2,(abs_le.mp (snd z hz)).2,b]
    · have h := deep.high i _ (fst z hz)
      unfold tag rad at h; unfold tag
      linarith only [h,hu.1,(abs_le.mp (snd z hz)).1,b]
  rw [Abacus.sum] at avg
  refine avg.trans_eq (Finset.sum_congr rfl (fun i _ => ?_))
  unfold pay
  rw [Abacus.add, S.tile (cf i)]
  congr 1
  · rw [Abacus.mul', Abacus.add, win_const S.hs]
    unfold tag
    rw [Abacus.add, win_const S.hs, (win S.s).add (fun _ => a) (fun u => u),
      win_const S.hs, win_id,add_zero]
  · unfold f
    rw [Abacus.sub, intg_deriv _ _ (S.cont_flux ..) (S.dedge p m x hd.ne' i)]

private lemma edge_values {l h} (deep : S.Deep p m x l h) (i) :
    S.edge p m x 0 i (l i) = p.rent G i (l i) * G.m i ∧ S.edge p m x 0 i (h i) = 0 := by
  have b (z : E × ℝ) (hz : z ∈ closedBall 0 m.r) : dist (x+z.1) x ≤ m.r := by
    rw [dist_eq_norm,add_sub_cancel_left]
    exact (pair_fst z).trans (by simpa using hz)
  have a (t c) (e : ∀ w, dist w x ≤ m.r → S.r i w t = c) :
      m.av (S.slice x 0 i t) = c := by
    refine (m.control.congr (by unfold slice; fun_prop) continuous_const
      (fun z hz => by simp [slice,e _ (b z hz)])).trans (m.const c)
  rw [edge,edge,a _ (G.m i),a _ 0,mul_zero]
  · exact ⟨rfl,rfl⟩
  · exact fun w hw => S.r_high i w (by linarith [deep.high i w hw,m.pos])
  · exact fun w hw => S.r_low i w (by linarith [deep.low i w hw,m.pos])

/-- Raw income over an integration band. -/
def take (l h : ℝ) (i) (x) :=
  l * G.y i + (intg l h (fun t => S.flow p i x t t) + p.rent G i l * G.m i)

@[fun_prop]
lemma take_cont (l h i) : Continuous (S.take p l h i) := by unfold take; fun_prop

/-- Integrated sweep estimate. -/
lemma band :
    ∃ l h, S.Deep p m x l h ∧
      m.av (fun z => G.e (x+z.1)) ≤
      ∑ i, (m.av (fun z => S.take p (l i) (h i) i (x+z.1)) -
        m.d (p.u i,0) (fun z => intg (l i) (h i) (fun t => S.r i (x+z.1) t)) -
        m.d (p.w,0) (fun z => intg (l i) (h i) (fun t => (t-p.g i)*S.r i (x+z.1) t))) := by
  obtain ⟨a,N,deep⟩ := S.exists_deep p m x
  let l := S.tag a
  let h := S.tag (a+S.ℓ*N)
  change S.Deep p m x l h at deep
  refine ⟨l,h,deep,?_⟩
  let rhs δ := ∑ i, ((l i + δ*m.av Prod.snd)*G.y i +
      (intg (l i) (h i) (S.regular p m x δ i) -
        (S.edge p m x δ i (h i) - S.edge p m x δ i (l i))))
  have cr : Continuous rhs := by unfold rhs; fun_prop
  have avg : m.av (fun z => G.e (x+z.1)) ≤ rhs 0 := by
    refine ge_of_tendsto (cr.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))) ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with δ hd
    exact S.averaged p m x a N hd.1 hd.2 deep
  unfold rhs at avg
  refine avg.trans_eq (Finset.sum_congr rfl ?_)
  intro i _
  obtain ⟨al,ah⟩ := S.edge_values p m x deep i
  rw [al,ah]
  unfold regular slice take
  simp only [zero_mul,add_zero]
  rw [Abacus.sub,Abacus.sub,m.control.swap_intg,(m.dc _).swap_intg,(m.dc _).swap_intg,
    Abacus.add,Abacus.add,m.const,m.const]
  · ring
  all_goals fun_prop
