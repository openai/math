module

public import OAI.NumberTheory.Langlands.Search.Upper.Chronicle
public import OAI.NumberTheory.Langlands.Search.Upper.Estimates
import OAI.NumberTheory.Langlands.Search.Upper.Advance
import OAI.NumberTheory.Langlands.Search.RouteFacts
public import OAI.NumberTheory.Langlands.Search.ScanResults.ScanApi
import OAI.NumberTheory.Langlands.UFrame.ApproxTendsto
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Backward propagation of shortfall bounds
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Upper

open Filter Topology Finset MeasureTheory

/-! ## Terminal region -/

variable {g n : ℕ} {p : Cfg g n} {V : Ax g → ℝ} {r h z : ℝ}
  {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice S] [Ranked S] [CutOK S]
  {H : Score L → Score S}
  {x : Tray g n L} {test : Score L}

theorem exact_end [ScanResults] (hc : 0 < p.c) (lift : IsGLift p.Λ H)
    (ok : x.OK p (g+1)) (done : Done p r x test) :
    rk (x.exact H z) = pScan g n z := by
  let l : Labels g n := default
  have eq (a) : x.spike a = x.spike l :=
    (ok.depends a l (fun j hj => (j.isLt.not_ge hj).elim)).1
  simp only [Tray.exact,pool,eq,iSup_const]
  exact ScanResults.rank p hc lift _
    (fun s => Score.Bounded.l2 (show (x.spike l s).Bounded from ⟨0,1,(ok.shape l s).range⟩))
    (done.grid l) (done.pair l) z

theorem end_bound [ScanResults] (v : ∀ i, 0 ≤ V i)
    {η δ : ℝ} (hp : 0 < h)
    (budget : r + η ≤ δ)
    (scan : pScan g n z / pScan g n 0 ≤ E z + η)
    (sh : Sharp p η) (cl : Clear p z δ H) (lift : IsGLift p.Λ H)
    (ok : x.OK p (g+1)) (ht : test.InRange 0 1) (done : Done p r x test)
    (u : ℝ) :
    miss p H (g+1) x test u z ≤ phi V h (u+δ) * E z + 2*η := by
  rw [miss,div_le_iff₀ (sh.pos _)]
  rcases le_total (u+δ) 1 with low|high
  · have gap := low_region (t := u) sh cl ok ht
      (fun l s => by linarith [sh.tiny',done.high l s])
    apply gap.trans
    apply mul_le_mul_of_nonneg_right _ (sh.pos _).le
    linarith [mul_nonneg (phi_nonneg V hp (u+δ)) (E_pos z).le, sh.eta_nn]
  rw [phi_high V v hp high, one_mul]
  refine (sub_le_self _ (rk_nonneg _)).trans ?_
  have close := close_region sh cl ok
  have diff := abs_le.mp ((abs_rk_sub_le_rdist ..).trans close)
  rw [exact_end sh.c lift ok done] at diff
  rw [← amount_end p,div_le_iff₀ (sh.pos _)] at scan
  linarith

/-! ## One step

We ask for the bound at a fixed z, slackened horizontally in the threshold
by δ, and vertically by ε. Uniformity in the threshold is essential.
-/

def leftOver (V : Ax g → ℝ) (i : ℕ) (j : Ax g) :=
  if i ≤ j.val then V j else 0

def Bound (m : Mesh) (p : Cfg g n) (V : Ax g → ℝ) (i : ℕ)
    (z h δ ε limit : ℝ) : Prop :=
  ∀ {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
      [CompleteLattice S] [Ranked S] [CutOK S]
      (H : Score L → Score S) (b : S → EReal),
    IsGLift p.Λ H → IsBudget b →
    ∀ r, 0 < r → r ≤ limit →
      ∀ x test, Route H b p r V i x test →
      ∀ u, m.op (g+1-i) (miss p H i x test u) z ≤
        phi (leftOver V i) h (u+δ) * E z + ε

theorem slice_rhs (i : Ax g) (u s h z c : ℝ) :
    (∫ q in (0:ℝ)..1,
      phi (leftOver V (i.val+1)) h (u+s+q/V i+s) * E z + c) =
        phi (leftOver V i) h (u+(s+s)) * E z + c := by
  have peel : Function.update (leftOver V i) i 0 = leftOver V (i.val+1) := by
    ext j
    by_cases eq : j = i
    · simp [eq,leftOver]
    rw [Function.update_of_ne eq]
    have : j.val ≠ i.val := fun h => eq (Fin.ext h)
    simp [leftOver,show i.val + 1 ≤ j.val ↔ i.val ≤ j.val by omega]
  have at_i : leftOver V i i = V i := ite_eq_left le_rfl
  have cont := phi_cont (h := h) (leftOver V (i.val+1))
  rw [phi_slice (leftOver V i) i, peel, at_i]
  simp_rw [show ∀ q : ℝ, u+s+q/V i+s = u+(s+s)+q/V i by intro; ring]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_mul_const]
  · simp
  · exact Continuous.intervalIntegrable (by fun_prop) ..
  · exact intervalIntegrable_const

theorem sum_draw {J : Type} [Fintype J] (D : Draw) (B : J → ℝ)
    (A : D.I → J → ℝ → ℝ) (hi : ∀ j k, IntervalIntegrable (A j k) volume 0 1)
    {R : ℝ → ℝ} (hR : Continuous R)
    {η c : ℝ} (nn : 0 ≤ c)
    (hb : ∀ k, B k ≤ D.avg (fun j => ∫ q in (0:ℝ)..1, A j k q) + η)
    (ha : ∀ j q, c * ∑ k, A j k q ≤ R q) :
    c * ∑ k, B k ≤ (∫ q in (0:ℝ)..1, R q) + c * Fintype.card J * η := by
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun k _ => hb k)) nn).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_add,mul_assoc c (Fintype.card J : ℝ)]
  apply add_le_add _ le_rfl
  rw [D.avg_sum, ← D.avg_mul, ← D.avg_const (∫ q in (0:ℝ)..1, R q)]
  apply D.avg_mono
  intro j
  rw [← intervalIntegral.integral_finsetSum (fun k _ => hi j k),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one _ (hR.intervalIntegrable ..)
    (fun q _ => ha j q)
  simpa only [Finset.sum_apply] using (IntervalIntegrable.sum univ fun k _ => hi j k).const_mul c

theorem bound_step (m : Mesh) (i : Ax g) (vp : 0 < V i)
    {J : Type} [Fintype J] {x : J → ℝ} {c : ℝ} (nn : 0 ≤ c)
    (expand : ∀ f, m.op (g+1-(i.val+1)) f z = c * ∑ k, f (x k))
    {δ ε η limit next : ℝ}
    (small : c * Fintype.card J * η ≤ ε/2)
    (adv : Advances p m (V i) (δ/2) η limit x)
    (ih : Bound m p V (i.val+1) z h (δ/2) (ε/2) next) :
    Bound m p V i z h δ ε (min limit next) := by
  intro L S _ _ _ _ _ _ H b lift budget r rp rb tray test route u
  obtain ⟨ok,ht,y,st⟩ := (route_step i.isLt).mp route
  obtain ⟨D,child,routes,ineq⟩ := adv H b lift budget rp (le_min_iff.mp rb).1
    i tray y test _ ok ht st (fun _ hr => hr.range)
  let R (q : ℝ) := phi (leftOver V (i.val+1)) h (u+δ/2+q/V i+δ/2) * E z + ε/2
  have rc : Continuous R := by
    have := phi_cont (h := h) (leftOver V (i.val+1))
    unfold R; fun_prop
  have eq : g+1-i.val = g+1-(i.val+1)+1 := by omega
  rw [eq, Mesh.op_succ', expand]
  apply le_trans (sum_draw D _ _ _ rc nn (ineq u) _)
  · unfold R
    rw [slice_rhs, add_halves]
    linarith
  · intro j k
    unfold miss
    exact (Bank.gap_int _ _ vp _).div_const _
  · intro j q
    have hu := ih H b lift budget r rp (le_min_iff.mp rb).2 y (child j) (routes j)
      (u+δ/2+q/V i)
    rwa [expand] at hu

variable [Estimates] [ScanResults]

theorem propagation {I : Type} (d : Setup I) (m : Mesh)
    {V : Ax d.g → ℝ} (vp : ∀ j, 0 < V j)
    {i : ℕ} (hi : i ≤ d.g+1)
    (z : ℝ) {h δ ε : ℝ} (hp : 0 < h) (dp : 0 < δ) (ep : 0 < ε) :
    ∃ limit > 0, ∀ᶠ w in d.W.f,
      Bound m (d.cfg w) V i z h δ ε limit := by
  induction hi using Nat.decreasingInduction generalizing δ ε with
  | self =>
    let η := min (δ/2) (ε/2)
    have yp : 0 < η := lt_min (by positivity) (by positivity)
    have yd : η ≤ δ/2 := min_le_left ..
    have ye : η ≤ ε/2 := min_le_right ..
    have scan := d.W.near_std_iff.mp (ScanResults.ratio d.W d.g _ d.W_n_top z)
    refine ⟨δ/2,by positivity,?_⟩
    filter_upwards [scan.eventually (ge_mem_nhds (show E z < E z + η by linarith)),
      Estimates.sharp d yp, Estimates.clear d z dp] with w ratio sh clear
    intro L S _ _ _ _ _ _ H b lift _ r _ rb tray test route u
    obtain ⟨ok,ht,done⟩ := (route_done le_rfl).mp route
    rw [Nat.sub_self,Mesh.op_zero]
    have v (j) : 0 ≤ leftOver V (d.g+1) j := by
      unfold leftOver; split
      · exact (vp j).le
      · exact le_rfl
    exact (end_bound v hp (by linarith : r+η≤δ) ratio sh (clear H lift)
      lift ok ht done u).trans (add_le_add le_rfl (by linarith))
  | of_succ i hi ih =>
    obtain ⟨J,fin,x,expand⟩ := m.expand (d.g+1-(i+1)) z
    let c := m.δ ^ (d.g+1-(i+1))
    have cp : 0 < c := pow_pos m.pos _
    let η := (ε/2) / (c * Fintype.card J + 1)
    have yp : 0 < η := by unfold η; positivity
    have small : c * Fintype.card J * η ≤ ε/2 := by
      have : (c * Fintype.card J + 1)*η = ε/2 := mul_div_cancel₀ _ (by positivity)
      linarith
    obtain ⟨limit,lp,adv⟩ := advances d m (vp ⟨i,hi⟩) (half_pos dp) yp x
    obtain ⟨next,np,qn⟩ := ih (half_pos dp) (half_pos ep)
    exact ⟨_,lt_min lp np,(adv.and qn).mono fun _ ⟨a,n⟩ =>
      bound_step m ⟨i,hi⟩ (vp _) cp.le expand small a n⟩

end OAI.NumberTheory.Langlands.Search.Upper

namespace OAI.NumberTheory.Langlands.Search.Upper

open Filter Topology Finset MeasureTheory

/-! ## Root saturation -/

variable {I : Type} (d : Setup I)
  {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  {S : d.Ω → Type} [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)]
  (H : ∀ w : d.Ω, Score (L w.2) → Score (S w))
  (b : ∀ w, S w → EReal)
  (x : ∀ w : d.Ω, Tray d.g (d.n w.2) (L w.2))

def bulk (w : d.Ω) (z) := rk (port d H x z w) / (d.cfg w).mass

variable [∀ i, CutOK (L i)] [∀ w, CutOK (S w)]
variable [Estimates] [ScanResults]
variable {d H b x} (inp : UpperInput d H b x)

omit [ScanResults] in
theorem mass_pos (d : Setup I) :
    ∀ᶠ w in d.W.f, 0 < (d.cfg w).mass := by
  filter_upwards [Estimates.sharp d zero_lt_one] with w sh
  exact amount_root (d.cfg w) ▸ sh.pos 0

include inp

theorem residual {f V} (hw : Witness d H b x f V)
    (m : Mesh) (z : ℝ) {h δ ε : ℝ} (hp : 0 < h) (dp : 0 < δ) (ep : 0 < ε) :
    ∀ᶠ w in d.W.f, ∀ u,
      m.op (d.g+1)
          (fun y => gap (port d H x y w) ((H w (f w.2)).ge u) / (d.cfg w).mass) z ≤
        phi V h (u+δ) * E z + ε := by
  obtain ⟨r,rp,q⟩ := propagation d m hw.1 (Nat.zero_le _) z hp dp ep
  filter_upwards [inp.lift,inp.budget,hw.2 r rp,q] with w lift budget route q'
  have bound := q' (H w) (b w) lift budget r rp le_rfl _ _ route
  have left : leftOver V 0 = V := by ext; simp [leftOver]
  intro u
  unfold miss at bound
  simpa only [amount_root,left,port,Nat.sub_zero] using bound u

open scoped RankMetric in
theorem bulk_bound (m : Mesh) (z : ℝ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ w in d.W.f, m.op (d.g+1) (bulk d H x w) z ≤ E z + ε := by
  obtain ⟨f,V,hw⟩ := inp.path
  filter_upwards [residual inp hw m z zero_lt_one zero_lt_one ep] with w hw'
  have t (y) : Tendsto (fun u => gap (port d H x y w) ((H w (f w.2)).ge u) / (d.cfg w).mass)
      atTop (𝓝 (bulk d H x w y)) := by
    let := Ranked.metricSpace (S w)
    have c : Continuous (fun a => rk (port d H x y w ⊓ a)) :=
      continuous_rk.comp (by fun_prop)
    have zero := (c.tendsto _).comp (H w (f w.2)).tendsto_ge_atTop
    unfold bulk gap
    simpa using ((tendsto_const_nhds (x := rk (port d H x y w))).sub zero).div_const (d.cfg w).mass
  apply le_of_tendsto (m.tendsto (d.g+1) t z)
  exact Eventually.of_forall fun u =>
    (hw' u).trans (add_le_add (mul_le_of_le_one_left (E_pos z).le (phi_le V zero_lt_one _)) le_rfl)

omit [ScanResults] in
theorem transfer (z : ℝ) (A : ∀ w, S w) {t : ℝ}
    (h : Tendsto (fun w => rk (port d H x z w ⊓ A w) / (d.cfg w).mass) d.W.f (𝓝 t)) :
    Tendsto (fun w => rk ((x w).exact (H w) z ⊓ A w) / (d.cfg w).mass) d.W.f (𝓝 t) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [Estimates.sharp d (half_pos ep), Estimates.clear d z zero_lt_one,
    inp.lift,inp.ok,mass_pos d,Metric.tendsto_nhds.mp h _ (half_pos ep)] with
    w sh cl lift ok mp close
  let e := (x w).exact (H w) z
  let v := port d H x z w
  have bound : rdist e v ≤ ε/2 * (d.cfg w).mass :=
    amount_root (d.cfg w) ▸ close_region sh (cl (H w) lift) ok
  have inter : rdist (e ⊓ A w) (v ⊓ A w) ≤ ε/2 * (d.cfg w).mass := by
    have r := rdist_sup_add_rdist_inf e (A w) v (A w)
    simpa only [rdist_self,add_zero] using
      (le_trans (le_add_of_nonneg_left (rdist_nonneg ..)) r) |>.trans
        (by simpa using bound)
  have diff : dist (rk (e ⊓ A w) / (d.cfg w).mass) (rk (v ⊓ A w) / (d.cfg w).mass) ≤ ε/2 := by
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos mp,div_le_iff₀ mp]
    exact (abs_rk_sub_le_rdist ..).trans inter
  exact (dist_triangle ..).trans_lt ((add_lt_add_of_le_of_lt diff close).trans_eq (add_halves ε))

omit [ScanResults] in
theorem transfer_size (z : ℝ) {t : ℝ}
    (h : Tendsto (fun w => bulk d H x w z) d.W.f (𝓝 t)) :
    Tendsto (fun w => rk ((x w).exact (H w) z) / (d.cfg w).mass) d.W.f (𝓝 t) := by
  simpa using transfer inp z (fun _ => ⊤) (by simpa [bulk] using h)

theorem size (z) : Tendsto (fun w => bulk d H x w z) d.W.f (𝓝 (E z)) := by
  let f z := limUnder d.W.f (fun w => bulk d H x w z)
  have cv (z) : Tendsto (fun w => bulk d H x w z) d.W.f (𝓝 (f z)) := by
    apply d.W.tendsto_limUnder_of_Icc (a := 0) (b := E (z-2*(d.g+1 : ℕ)) + 1)
    filter_upwards [mass_pos d,bulk_bound inp Mesh.single
      (z-2*(d.g+1 : ℕ)) zero_lt_one] with w mp up
    rw [Mesh.single_op, sub_add_cancel] at up
    exact ⟨div_nonneg (rk_nonneg _) mp.le,up⟩
  have lo (z) : E z ≤ f z :=
    d.W.le_of_nearLE tendsto_const_nhds (transfer_size inp z (cv z)) (inp.lower.size z)
  have anti : Antitone f := by
    intro z y h
    apply le_of_tendsto_of_tendsto (cv y) (cv z)
    filter_upwards [mass_pos d] with w mp
    exact div_le_div_of_nonneg_right (rk_mono (anti_region (H w) (x w) h)) mp.le
  have upper (m : Mesh) (z) : m.op (d.g+1) f z ≤ E z :=
    le_of_forall_pos_le_add fun _ ep =>
      le_of_tendsto (m.tendsto _ cv z) (bulk_bound inp m z ep)
  rw [← saturate_mass (d.g+1) upper lo anti z]
  exact cv z

theorem port_pos (z) : ∀ᶠ w in d.W.f, 0 < rk (port d H x z w) := by
  filter_upwards [mass_pos d, (size inp z).eventually (lt_mem_nhds (E_pos z))] with w mp hp
  unfold bulk at hp
  exact (div_pos_iff_of_pos_right mp).mp hp

theorem track_limit (f : ∀ i, Score (L i)) (z t : ℝ) :
    Tendsto (fun w => rk (port d H x z w ⊓ (H w (f w.2)).ge t) / (d.cfg w).mass)
      d.W.f (𝓝 (track d H x f z t)) := by
  apply d.W.tendsto_limUnder_of_Icc (a := 0) (b := E z + 1)
  filter_upwards [mass_pos d,(size inp z).eventually (ge_mem_nhds (lt_add_one _))] with w mp up
  exact ⟨div_nonneg (rk_nonneg _) mp.le,
    (div_le_div_of_nonneg_right (rk_mono inf_le_left) mp.le).trans up⟩

theorem residual_limit {f V} (hw : Witness d H b x f V)
    (m : Mesh) (u z : ℝ) {h : ℝ} (hp : 0 < h) :
    m.op (d.g+1) (fun y => E y - track d H x f y u) z ≤ phi V h u * E z := by
  have cv (y) :
      Tendsto (fun w => gap (port d H x y w) ((H w (f w.2)).ge u) / (d.cfg w).mass)
        d.W.f (𝓝 (E y - track d H x f y u)) := by
    simp_rw [gap,sub_div]
    exact (size inp y).sub (track_limit inp f y u)
  have t : Tendsto (fun δ => phi V h (u+δ)*E z + δ) (𝓝[>] (0:ℝ))
      (𝓝 (phi V h u * E z)) := by
    have c : Continuous (fun δ => phi V h (u+δ)*E z + δ) :=
      (((phi_cont V).comp (continuous_const.add continuous_id)).mul continuous_const).add
        continuous_id
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with δ dp
  exact le_of_tendsto (m.tendsto _ cv z)
    ((residual inp hw m z hp dp dp).mono (fun w g => g u))

theorem dust_limit (z : ℝ) :
    Tendsto (fun w => dust d.g (d.n w.2) / rk (port d H x z w)) d.W.f (𝓝 0) := by
  have n : Tendsto (fun w => dust d.g (d.n w.2) / (d.cfg w).mass) d.W.f (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [Estimates.sharp d (half_pos ep),mass_pos d] with w sh mp
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg sh.dust_nn mp.le)]
    apply lt_of_le_of_lt _ (half_lt_self ep)
    rw [div_le_iff₀ mp, ← amount_root]
    exact sh.small.trans (sh.per 0)
  have t := n.div (size inp z) (E_pos z).ne'
  rw [zero_div] at t
  refine t.congr' ?_
  filter_upwards [mass_pos d] with w mp
  dsimp [bulk]
  rw [div_div_div_cancel_right₀ mp.ne']

theorem dust_squeeze (z : ℝ) {f : d.Ω → ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ w in d.W.f,
      0 ≤ f w ∧ f w ≤ δ * rk (port d H x z w) + dust d.g (d.n w.2)) :
    Tendsto (fun w => f w / rk (port d H x z w)) d.W.f (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [h _ (half_pos ep),port_pos inp z,
    (dust_limit inp z).eventually (gt_mem_nhds (half_pos ep))] with w hw hp hd
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hw.1 hp.le), div_lt_iff₀ hp]
  linarith [hw.2,(div_lt_iff₀ hp).mp hd]

omit [ScanResults] in
theorem region (z a c) {δ : ℝ} (dp : 0 < δ) :
    ∀ᶠ w in d.W.f, RegionView d.g (d.n w.2) δ a c (H w) (port d H x z w) := by
  filter_upwards [inp.lift,inp.ok, Estimates.region d z a c dp] with w lift ok reg
  exact reg (H w) lift 0 _ ok

theorem conditions (z : ℝ) : Conditions d H x z where
  pos := port_pos inp z
  size := size inp z
  size_exact := transfer_size inp z (size inp z)
  track f t := track_limit inp f z t
  track_exact f t := transfer inp z _ (track_limit inp f z t)
  lower := by
    intro f a c hf t ht
    refine dust_squeeze inp z ?_
    intro δ dp
    filter_upwards [hf,region inp z a c (sub_pos.mpr ht)] with w h reg
    exact ⟨gap_nonneg .., le_trans (by simpa using reg.lo h)
      (le_add_of_nonneg_left (mul_nonneg dp.le (rk_nonneg _)))⟩
  order := by
    intro f g a c hf t u ht
    refine dust_squeeze inp z ?_
    intro δ dp
    filter_upwards [hf,region inp z a c (sub_pos.mpr ht)] with w h reg
    exact ⟨gap_nonneg .., le_trans (by simpa using reg.order h.1 h.2.1 h.2.2.1 h.2.2.2 u)
      (le_add_of_nonneg_left (mul_nonneg dp.le (rk_nonneg _)))⟩
  lower_tail := by
    intro f a c hf
    refine dust_squeeze inp z ?_
    intro δ dp
    filter_upwards [hf,region inp z a c dp] with w h reg
    exact ⟨integral_nonneg (fun _ => sq_nonneg _),reg.lower_tail h⟩
  upper_tail := by
    intro f a c hf split
    refine dust_squeeze inp z ?_
    intro δ dp
    filter_upwards [hf,split,region inp z a c dp] with w h s reg
    exact ⟨integral_nonneg (fun _ => sq_nonneg _),reg.upper_tail h s⟩

theorem size_factor :
    ∀ᶠ w in d.W.f,
      (d.cfg w).mass ≤ 2 * rk (port d H x 0 w) ∧
      rk (port d H x 0 w) ≤ 2 * (d.cfg w).mass := by
  have t := size inp 0
  rw [show E 0 = 1 by simp [E]] at t
  filter_upwards [mass_pos d,
    t.eventually (Icc_mem_nhds (by norm_num : (1:ℝ)/2 < 1) (by norm_num : (1:ℝ) < 2))]
    with w mp h
  have l := (le_div_iff₀ mp).mp h.1
  exact ⟨by linarith,(div_le_iff₀ mp).mp h.2⟩

omit [ScanResults] [∀ w, CutOK (S w)] in
theorem cost_bound {η : ℝ} (hp : 0 < η) :
    ∀ᶠ w in d.W.f, ∃ c : ℝ, 0 ≤ c ∧ b w (port d H x 0 w) = ↑c ∧
      c * (d.cfg w).Λ ≤ η * (d.cfg w).mass := by
  filter_upwards [inp.ok,inp.budget,inp.cheap,Estimates.sharp d hp] with w ok bd ch sh
  let bank : Bank (S w) := ⟨b w,1,bd,zero_lt_one⟩
  have bound : bank.OK (port d H x 0 w) ∧
      bank.cost (port d H x 0 w) ≤
        count d.g (d.n w.2) 0 * tailBase d.g (d.n w.2)^2 := by
    rw [port,region_sup (H w) ok,count, ← card_univ]
    apply bank.cheap_family
    intro j _
    rw [show bank.M = 1 from rfl, one_mul]
    exact ch _ _ _
  refine ⟨_, bank.nn (port d H x 0 w), ?_, ?_⟩
  · have := bank.ok_price bound.1
    rwa [show bank.M = 1 from rfl,one_mul] at this
  · rw [← amount_root]
    apply (mul_le_mul_of_nonneg_right bound.2 ((d.cfg w).Λ_pos sh.c).le).trans
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (sh.cheap_scaled.trans sh.small) (count_nn ..)).trans
      (sh.total 0)

public theorem chronicle : Chronicle d H b x where
  input := inp
  pos := mass_pos d
  conditions := conditions inp
  pass hw _ ha C dom := call_pass _ _ _ (fun i => (hw.1 i).le) (residual_limit inp hw) ha C dom
  size_band := by
    obtain ⟨k,h⟩ := Estimates.band d
    refine ⟨k,?_⟩
    filter_upwards [h,size_factor inp] with w band size
    have tp : 0 < tailBase d.g (d.n w.2) := Real.exp_pos _
    exact ⟨(le_div_iff₀ tp).mpr (by linarith [band.1,size.1]),
      (div_le_iff₀ tp).mpr (size.2.trans band.2)⟩
  cost := by
    let f (w : d.Ω) := (b w (port d H x 0 w)).toReal *
      ((d.cfg w).Λ / rk (port d H x 0 w))
    have t : Tendsto f d.W.f (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε ep
      filter_upwards [cost_bound inp (show 0 < ε/3 by positivity),
        size_factor inp, port_pos inp 0] with w cost size pos
      obtain ⟨c,cn,eq,low⟩ := cost
      have nn := mul_nonneg cn ((d.cfg w).Λ_pos d.c_pos).le
      unfold f
      rw [eq,EReal.toReal_coe, Real.dist_eq, sub_zero, ← mul_div_assoc,
        abs_of_nonneg (div_nonneg nn pos.le), div_lt_iff₀ pos]
      linarith [mul_le_mul_of_nonneg_left size.1 ep.le,mul_pos ep pos]
    have tc := (continuous_coe_real_ereal.tendsto 0).comp t
    rw [EReal.coe_zero] at tc
    apply tc.congr'
    filter_upwards [cost_bound inp zero_lt_one] with w cost
    obtain ⟨c,_,eq,_⟩ := cost
    simp [f,eq]

end OAI.NumberTheory.Langlands.Search.Upper
