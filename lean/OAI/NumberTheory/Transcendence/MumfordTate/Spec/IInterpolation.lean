module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.IResolution
public import Mathlib.Algebra.MvPolynomial.Eval
import OAI.NumberTheory.Transcendence.Exponential.Siegel.ComplexBounds

/-! # Algebraic containment by interpolation

For a subset Z of affine space, if every ultrafilter is captured in a
lower dimensional analytic patch at its projective limit, landing inside
the closure of Z, then Z lies in a hypersurface.
We reuse jet bounds of `OAI.NumberTheory.Transcendence.Exponential.Siegel`.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric Set

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.Patch

variable {n m d : ℕ}

abbrev PolyRing (n : ℕ) := MvPolynomial (Fin n) ℂ

def dehom (v : E (n+1)) : E n := (v 0)⁻¹ • base v

def encode (x : E n) : E (n+1) := (split 0).symm (x,1)

@[simp] lemma encode_zero (x : E n) : encode x 0 = 1 := split_symm_apply ..

@[simp] lemma base_encode (x : E n) : base (encode x) = x := drop_split_symm ..

variable {v : E (n+1)}

lemma base_smul (c : ℂ) (v : E (n+1)) : base (c • v) = c • base v := rfl

lemma recover (h : v 0 ≠ 0) : v 0 • encode (dehom v) = v :=
  eq_of_drop (i:=0) (by rw [base_smul,base_encode,dehom,smul_inv_smul₀ h])
    (by simp)

lemma dehom_encode (x : E n) : dehom (encode x) = x := by simp [dehom]

lemma dehom_smul {c : ℂ} (hc : c ≠ 0) (v : E (n+1)) :
    dehom (c • v) = dehom v := by
  simp [dehom,base_smul,mul_smul,inv_smul_smul₀ hc]

lemma proportional {w : E (n+1)} (hv : v 0 ≠ 0) (hw : w 0 ≠ 0)
    (h : dehom v = dehom w) : ∃ c : ℂ, c • w = v := by
  refine ⟨v 0 / w 0, ?_⟩
  calc
    _ = (v 0 / w 0) • w 0 • encode (dehom w) := by rw [recover hw]
    _ = v := by rw [← mul_smul,div_mul_cancel₀ _ hw,← h,recover hv]

def boundedLift (Z : Set (E n)) : Set (E (n+1)) :=
  {v | ‖v‖ ≤ 2 ∧ v 0 ≠ 0 ∧ dehom v ∈ Z}

structure Tile (Z : Set (E n)) (d : ℕ) where
  R : ℝ
  pos : 0 < R
  f : E d → E (n+1)
  analytic : AnalyticOnNhd ℂ f (ball 0 R)
  maps : MapsTo f (ball 0 R) (closure (boundedLift Z))

variable {Z : Set (E n)}

def Tile.covers (t : Tile Z d) (x : E n) : Prop :=
  ∃ z ∈ ball 0 (t.R/2), 1 ≤ ‖t.f z‖ ∧ t.f z 0 ≠ 0 ∧ dehom (t.f z) = x

lemma analytic_base (v : E (n+1)) : AnalyticAt ℂ base v :=
  analyticAt_fst.comp ((split 0).analyticAt v)

lemma pad_one (t : Tile Z d) :
    ∃ t' : Tile Z (d+1), ∀ x, t.covers x → t'.covers x := by
  have hm : MapsTo base (ball (0 : E (d+1)) t.R) (ball 0 t.R) := by
    intro z hz
    rw [mem_ball, dist_zero_right, pi_norm_lt_iff t.pos] at *
    exact fun _ => hz _
  refine ⟨⟨t.R,t.pos,t.f ∘ base,fun _ hz => (t.analytic _ (hm hz)).comp (analytic_base _),
    t.maps.comp hm⟩,?_⟩
  rintro x ⟨z,hz,h⟩
  let w := (split 0).symm (z,0)
  have he : base w = z := drop_split_symm ..
  have hw : w ∈ ball 0 (t.R/2) := by
    rw [mem_ball, dist_zero_right, pi_norm_lt_iff (half_pos t.pos)] at hz ⊢
    intro i
    induction i using Fin.succAboveCases 0
    · simpa [w] using half_pos t.pos
    · rename_i j
      change ‖base w j‖ < _
      rw [he]
      exact hz j
  refine ⟨w,hw,?_⟩
  simpa [he] using h

lemma pad (t : Tile Z d) (hd : d ≤ m) :
    ∃ t' : Tile Z m, ∀ x, t.covers x → t'.covers x := by
  induction m, hd using Nat.le_induction with
  | base => exact ⟨t,fun _ => id⟩
  | succ _ _ ih =>
    obtain ⟨t',h⟩ := ih
    obtain ⟨t'',h'⟩ := pad_one t'
    exact ⟨t'',fun x hx => h' x (h x hx)⟩

lemma finite_capture {α ι : Type*} {P : ι → α → Prop}
    (h : ∀ U : Ultrafilter α, ∃ i, ∀ᶠ x in U, P i x) :
    ∃ s : Finset ι, ∀ x, ∃ i ∈ s, P i x := by
  classical
  by_contra! hx
  choose f hf using hx
  let V : Ultrafilter (Finset ι) := Ultrafilter.of atTop
  obtain ⟨i,hi⟩ := h (V.map f)
  have hmem : ∀ᶠ s in V, ({i} : Finset ι) ≤ s :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  obtain ⟨s,hs,e⟩ := (hmem.and (show ∀ᶠ s in V, P i (f s) from hi)).exists
  exact hf s i (hs (Finset.mem_singleton_self _)) e

def Captured (Z : Set (E n)) : Prop :=
  ∀ U : Ultrafilter Z, ∃ d < n, ∃ t : Tile Z d, ∀ᶠ (x : Z) in U, t.covers x.val

lemma Captured.finite (h : Captured Z) :
    ∃ s : Finset (Tile Z (n-1)), ∀ x : Z, ∃ t ∈ s, t.covers x.val := by
  apply finite_capture
  intro U
  obtain ⟨d,hd,t,ht⟩ := h U
  obtain ⟨t',ht'⟩ := pad t (show d ≤ n-1 by omega)
  exact ⟨t',ht.mono (fun _ => ht' _)⟩

abbrev Box (n k : ℕ) := Fin n → Fin (k+1)

variable {k : ℕ}

def atom (a : Box n k) (v : E (n+1)) : ℂ :=
  ∏ i, base v i ^ (a i).val * v 0 ^ (k - (a i).val)

lemma analytic_atom (a : Box n k) (v) : AnalyticAt ℂ (atom a) v :=
  Finset.analyticAt_fun_prod _ (fun i _ =>
    (((analytic_coord i _).comp (analytic_base v)).pow _).mul ((analytic_coord 0 v).pow _))

lemma atom_smul (a : Box n k) (v) (c : ℂ) :
    atom a (c • v) = c^(k*n) * atom a v := by
  rw [pow_mul, show (c^k)^n = ∏ _ : Fin n, c^k by simp, atom, atom,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [base_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_pow,mul_pow,
    mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le (Nat.lt_succ_iff.mp (a i).isLt)]

def form (u : Box n k → ℂ) (v) := ∑ a, u a * atom a v

lemma analytic_form (u : Box n k → ℂ) (v) : AnalyticAt ℂ (form u) v :=
  Finset.analyticAt_fun_sum _ (fun a _ => analyticAt_const.mul (analytic_atom a v))

lemma form_smul (u : Box n k → ℂ) (v) (c : ℂ) :
    form u (c • v) = c^(k*n) * form u v := by
  rw [form,form,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [atom_smul,mul_left_comm]

open MvPolynomial in
lemma polynomial_of_form (u : Box n k → ℂ) (hu : u ≠ 0) :
    ∃ p : PolyRing n, p ≠ 0 ∧ ∀ x, p.eval x = form u (encode x) := by
  let e (a : Box n k) := Finsupp.equivFunOnFinite.symm (fun i => (a i).val)
  have he : Function.Injective e := fun a b h => funext fun i =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)
  let p := ∑ a, monomial (e a) (u a)
  have hcoeff (a) : p.coeff (e a) = u a := by
    simp [p, coeff_monomial, he.eq_iff]
  refine ⟨p, fun h => hu (funext fun a => by rw [← hcoeff,h]; simp), fun x => ?_⟩
  unfold p
  rw [map_sum,form]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  rw [atom,base_encode]
  simp [e]

lemma exists_k (hn : 0 < n) (b : ℕ) :
    ∃ k : ℕ, b * (k*n+1)^(n-1) < (k+1)^n := by
  let k := b * n^(n-1)
  refine ⟨k, ?_⟩
  calc
    _ ≤ b * ((k+1)*n)^(n-1) := by
      gcongr
      simpa only [Nat.add_mul, one_mul] using Nat.add_le_add_left hn (k*n)
    _ = k * (k+1)^(n-1) := by rw [mul_pow,mul_comm _ (n^_),← mul_assoc]
    _ < (k+1) * (k+1)^(n-1) := by gcongr; omega
    _ = _ := by rw [← pow_succ', Nat.sub_add_cancel hn]

open OAI.NumberTheory.Transcendence.Exponential.Siegel in
lemma small_form (hn : 0 < n) (s : Finset (Tile Z (n-1))) :
    ∃ k, ∃ u : Box n k → ℂ, u ≠ 0 ∧
      ∀ b : ℝ, (∀ v ∈ closure (boundedLift Z), ‖form u v‖ ≤ b) →
        ∀ t ∈ s, ∀ z ∈ ball 0 (t.R/2), ‖form u (t.f z)‖ ≤ b * (1/2)^(k*n+1) := by
  obtain ⟨k,hk⟩ := exists_k hn (Fintype.card s)
  obtain ⟨u,hu,h⟩ := kill_jets (fun (a : Box n k) (t : s) z => atom a (t.1.f z))
    (fun a t => (analytic_atom a _).comp (t.1.analytic _ (mem_ball_self t.1.pos)))
    (n:=k*n) (by simpa [Box] using hk)
  exact ⟨k,u,hu,fun b hb t ht _ hz => jet_schwarz (f:=form u ∘ t.f)
    (fun _ h => (analytic_form u _).comp (t.analytic _ h))
    (h ⟨t,ht⟩) (fun _ h => hb _ (t.maps h)) hz⟩

theorem Captured.polynomial (hc : Captured Z) :
    ∃ p : PolyRing n, p ≠ 0 ∧ ∀ x ∈ Z, p.eval x = 0 := by
  by_cases hZ : Z.Nonempty
  swap
  · exact ⟨1,one_ne_zero,fun x hx => (hZ ⟨x,hx⟩).elim⟩
  have hn : 0 < n := by
    obtain ⟨d,hd,_⟩ := hc (pure ⟨_,hZ.choose_spec⟩)
    omega
  obtain ⟨s,hs⟩ := hc.finite
  obtain ⟨k,u,hu,h⟩ := small_form hn s
  obtain ⟨p,hp,hp'⟩ := polynomial_of_form u hu
  have hcont : Continuous (fun v => ‖form u v‖) :=
    (continuous_iff_continuousAt.mpr fun v => (analytic_form u v).continuousAt).norm
  have hne : (closure (boundedLift Z)).Nonempty := by
    obtain ⟨t,-,-⟩ := hs ⟨_,hZ.choose_spec⟩
    exact ⟨_,t.maps (mem_ball_self t.pos)⟩
  have hK : IsCompact (closure (boundedLift Z)) :=
    (isCompact_closedBall 0 2).of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ hv => by simpa using hv.1) isClosed_closedBall)
  obtain ⟨v,hv,hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
  let b := ‖form u v‖
  have hb : 0 ≤ b := norm_nonneg _
  have hbound (w) (hw : w ∈ closure (boundedLift Z)) : ‖form u w‖ ≤ b := hmax hw
  have hhalf : boundedLift Z ⊆ {w | ‖form u w‖ ≤ b / 2} := by
    rintro w ⟨hw,hw0,hZ⟩
    obtain ⟨t,ht,z,hz,h1,h0,he⟩ := hs ⟨_,hZ⟩
    obtain ⟨c,hc⟩ := proportional hw0 h0 he.symm
    have hc2 : ‖c‖ ≤ 2 := calc
      _ ≤ ‖c‖ * ‖t.f z‖ := le_mul_of_one_le_right (norm_nonneg _) h1
      _ ≤ _ := by rwa [← norm_smul,hc]
    change ‖form u w‖ ≤ _
    rw [← hc,form_smul,norm_mul,norm_pow]
    calc
      _ ≤ 2^(k*n) * (b * (1/2)^(k*n+1)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc2 _) (h b hbound t ht z hz)
          (norm_nonneg _) (by positivity)
      _ = _ := by rw [div_pow,one_pow,pow_succ]; field_simp
  have h0 : b = 0 := by
    have : b ≤ b / 2 := closure_minimal hhalf (isClosed_le hcont continuous_const) hv
    linarith
  refine ⟨p,hp,fun x hx => ?_⟩
  obtain ⟨t,ht,z,hz,-,hne,he⟩ := hs ⟨x,hx⟩
  obtain ⟨c,hc⟩ := proportional (v:=encode x) (by simp) hne
    ((dehom_encode x).trans he.symm)
  have hvan : form u (t.f z) = 0 := by simpa [h0] using h b hbound t ht z hz
  rw [hp',← hc,form_smul,hvan,mul_zero]

/-! ### Capturing from a local criterion -/

variable {J : Finset (Fin m)} {z : E m}

lemma Star.mono (h : Star J z) {K} (e : K ⊆ J) : Star K z :=
  fun i hi => h i (e hi)

lemma Star.smul (h : Star J z) {c : ℂ} (hc : c ≠ 0) : Star J (c • z) :=
  fun i hi => mul_ne_zero hc (h i hi)

lemma Star.eventually (h : Star J z) : ∀ᶠ w in 𝓝 z, Star J w := by
  unfold Star
  exact eventually_all.mpr fun i => eventually_all.mpr fun hi =>
    (continuous_apply i).continuousAt.eventually_ne (h i hi)

def disc (J : Finset (Fin m)) : Set (E m) := ball 0 1 ∩ {z | Star J z}

def Fills (B Z : Set (E n)) : Prop :=
  ∀ {S : Type} {U : Ultrafilter S} {m} {y : Probe U m} {J}
    (g : E m → E n),
    y.Min → y.Reduced J →
    AnalyticOnNhd ℂ g (disc J) → MapsTo g (disc J) B →
    (∀ᶠ s in U, g (y s) ∈ Z) →
    (∀ᶠ z in 𝓝 0, Star .univ z → g z ∈ Z)

lemma dense_star (J : Finset (Fin m)) : Dense {z : E m | Star J z} :=
  dense_pi (s := fun _ => {(0:ℂ)}ᶜ) (J : Set (Fin m)) (fun _ _ => dense_compl_singleton 0)

lemma Fills.small {B} (h : Fills B Z) {S : Type} {U : Ultrafilter S} {y : Probe U m}
    (hy : y.Min) (hr : y.Reduced J) {g : E m → E n}
    (hg : ∀ᶠ z in 𝓝 0, Star J z → AnalyticAt ℂ g z ∧ g z ∈ B)
    (he : ∀ᶠ s in U, g (y s) ∈ Z) :
    ∀ᶠ z in 𝓝 0, Star .univ z → g z ∈ Z := by
  obtain ⟨r,hpos,hg⟩ := Metric.mem_nhds_iff.mp hg
  let c : ℂ := r
  have hc : c ≠ 0 := by unfold c; exact_mod_cast hpos.ne'
  have hscaled (z) (hz : z ∈ disc J) : AnalyticAt ℂ g (c • z) ∧ g (c • z) ∈ B := by
    have hz' : ‖z‖ < 1 := by simpa using hz.1
    apply hg _ (hz.2.smul hc)
    rw [mem_ball,dist_zero_right,norm_smul, show ‖c‖ = r from by simp [c,abs_of_pos hpos]]
    exact mul_lt_of_lt_one_right hpos hz'
  obtain ⟨x,hx,hxr,eq⟩ := shrink_probe hy hr hc
  have hs := h (fun w => g (c • w)) hx hxr
    (fun z hz => (hscaled z hz).1.comp
      ((analyticAt_const (v:=c) (𝕜:=ℂ) (x:=z)).smul analyticAt_id))
    (fun z hz => (hscaled z hz).2)
    (he.mono fun s hs => by simpa only [eq] using hs)
  have ht : Tendsto (fun z : E m => c⁻¹ • z) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_const.smul continuous_id'
      (M:=ℂ) (Y:=E m) (f:=fun _ => c⁻¹)).tendsto 0
  filter_upwards [ht.eventually hs] with z hz hstar
  simpa only [smul_inv_smul₀ hc] using hz (hstar.smul (inv_ne_zero hc))

open MvPolynomial in
lemma homogenize (f : PolyRing n) :
    ∃ d : ℕ, ∃ F : E (n+1) → ℂ, (∀ v, AnalyticAt ℂ F v) ∧
      ∀ v, v 0 ≠ 0 → F v = v 0 ^ d * f.eval (dehom v) := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0,fun _ => a,fun _ => analyticAt_const,by simp⟩
  | add f g ihf ihg =>
    obtain ⟨d,F,hF,eF⟩ := ihf
    obtain ⟨e,G,hG,eG⟩ := ihg
    exact ⟨d+e,fun v => v 0 ^ e * F v + v 0 ^ d * G v,
      fun v => (((analytic_coord 0 v).pow _).mul (hF v)).add
        (((analytic_coord 0 v).pow _).mul (hG v)),
      fun v hv => by beta_reduce; rw [eF v hv,eG v hv,map_add,pow_add]; ring⟩
  | mul_X f i ih =>
    obtain ⟨d,F,hF,eF⟩ := ih
    refine ⟨d+1,fun v => F v * base v i,
      fun v => (hF v).mul ((analytic_coord i _).comp (analytic_base _)),fun v hv => ?_⟩
    beta_reduce; rw [eF v hv,map_mul,eval_X,pow_succ]
    have e : base v i = v 0 * dehom v i := (mul_inv_cancel_left₀ hv _).symm
    rw [e]; ring

lemma boundary (f : PolyRing n) :
    ∃ G : E (n+1) → ℂ, (∀ v, AnalyticAt ℂ G v) ∧
      ∀ v, G v ≠ 0 ↔ (v 0 ≠ 0 ∧ f.eval (dehom v) ≠ 0) := by
  obtain ⟨d,F,hF,e⟩ := homogenize f
  refine ⟨fun v => v 0 * F v, fun v => (analytic_coord 0 v).mul (hF v), fun v => ?_⟩
  by_cases hv : v 0 = 0
  · simp [hv]
  · simp [e v hv,hv]

lemma analytic_dehom (hv : v 0 ≠ 0) : AnalyticAt ℂ dehom v :=
  ((analytic_coord 0 v).inv hv).smul (analytic_base v)

lemma encode_continuous : Continuous (encode (n:=n)) :=
  (split 0).symm.continuous.comp (continuous_id.prodMk continuous_const)

def normalize (j : Fin (n+1)) (x : E n) :=
  (encode x j)⁻¹ • encode x

lemma normalize_ok {j} {x : E n} (h : encode x j ≠ 0) :
    normalize j x j = 1 ∧ normalize j x 0 ≠ 0 ∧ dehom (normalize j x) = x := by
  simp [normalize,h,dehom_smul (inv_ne_zero h),dehom_encode]

lemma normalize_exists (x : E n) :
    ∃ j, encode x j ≠ 0 ∧ ‖normalize j x‖ ≤ 1 := by
  obtain ⟨j,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖encode x i‖) Finset.univ_nonempty
  have hpos : 0 < ‖encode x j‖ := lt_of_lt_of_le (by simp) (h 0 (Finset.mem_univ _))
  refine ⟨j,norm_pos_iff.mp hpos, (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_⟩
  rw [normalize,Pi.smul_apply,norm_smul,norm_inv,inv_mul_le_iff₀ hpos,mul_one]
  exact h _ (Finset.mem_univ _)

lemma initial (U : Ultrafilter Z) :
    ∃ (p : Probe U n) (A : E n → E (n+1)), AnalyticAt ℂ A 0 ∧ ‖A 0‖ ≤ 1 ∧
      ∀ᶠ (s : Z) in U, A (p s) 0 ≠ 0 ∧ dehom (A (p s)) = s.val ∧ 1 ≤ ‖A (p s)‖ ∧
        𝓝 s.val ≤ map (dehom ∘ A) (𝓝 (p s)) := by
  obtain ⟨j,h⟩ : ∃ j, ∀ᶠ (s : Z) in U, encode s.val j ≠ 0 ∧ ‖normalize j s.val‖ ≤ 1 := by
    rw [← Ultrafilter.eventually_exists_iff]
    exact .of_forall fun s => normalize_exists _
  obtain ⟨w,_,hw⟩ := limit_in_compact (U:=U) (f:=fun s : Z => normalize j s.val)
    (isCompact_closedBall 0 1) (h.mono fun _ hs => by simpa using hs.2)
  let b (x : E n) := dropChart j (normalize j x) - dropChart j w
  have hdrop : Continuous (dropChart j) := (split j).continuous.fst
  let p : Probe U n := ⟨fun s => b s.val, by
    simpa [Function.comp_def,b] using
      ((hdrop.tendsto w).comp hw).sub_const (dropChart j w)⟩
  let A (z : E n) := (split j).symm (z + dropChart j w,(1 : ℂ))
  have hA : AnalyticAt ℂ A 0 := ((split j).symm.analyticAt _).comp
    ((analyticAt_id.add analyticAt_const).prod analyticAt_const)
  have he (x : E n) (hx : encode x j ≠ 0) : A (b x) = normalize j x := by
    unfold A b
    rw [sub_add_cancel,← (normalize_ok hx).1, split_join]
  refine ⟨p,A,hA,?_,?_⟩
  · exact le_of_tendsto (hA.continuousAt.tendsto.comp p.tendsto).norm (h.mono fun s hs => by
      change ‖A (b s.val)‖ ≤ _
      rw [he _ hs.1]
      exact hs.2)
  filter_upwards [h] with s hs
  rw [show p s = b s.val from rfl, he _ hs.1]
  obtain ⟨h1,h0,hx⟩ := normalize_ok hs.1
  refine ⟨h0,hx,?_,?_⟩
  · simpa [h1] using norm_le_pi_norm (normalize j s.val) j
  have hc : ContinuousAt (fun x => encode x j) s.val :=
    ((continuous_apply j).comp encode_continuous).continuousAt
  have hb : ContinuousAt b s.val :=
    (hdrop.continuousAt.comp ((hc.inv₀ hs.1).smul encode_continuous.continuousAt)).sub
      continuousAt_const
  have ee : (dehom ∘ A) ∘ b =ᶠ[𝓝 s.val] id :=
    (hc.eventually_ne hs.1).mono fun x hx =>
      (congrArg dehom (he x hx)).trans (normalize_ok hx).2.2
  apply le_trans _ (map_mono hb.tendsto)
  rw [map_map,map_congr ee,map_id]

lemma tile_of_star {U : Ultrafilter Z} {y : Probe U m} {A : E m → E (n+1)}
    (ha : AnalyticAt ℂ A 0)
    (h : ∀ᶠ z in 𝓝 0, Star .univ z → A z ∈ boundedLift Z)
    (he : ∀ᶠ (s : Z) in U, A (y s) 0 ≠ 0 ∧ dehom (A (y s)) = s.val ∧ 1 ≤ ‖A (y s)‖) :
    ∃ t : Tile Z m, ∀ᶠ (s : Z) in U, t.covers s.val := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and h)
  have hm : MapsTo A (ball 0 r) (closure (boundedLift Z)) := by
    intro z hz
    apply mem_closure_iff_frequently.mpr
    intro hn
    obtain ⟨w,⟨hw,hz⟩,he⟩ := (((mem_closure_iff_frequently.mp (dense_star .univ z)).and_eventually
      (isOpen_ball.eventually_mem hz)).and_eventually ((hh hz).1.continuousAt.tendsto.eventually hn)).exists
    exact he ((hh hz).2 hw)
  refine ⟨⟨r,hr,A,fun _ hz => (hh hz).1,hm⟩,?_⟩
  filter_upwards [y.tendsto.eventually (eventually_mem_set.mpr
    (ball_mem_nhds _ (half_pos hr))),he] with s hs es
  exact ⟨y s,hs,es.2.2,es.1,es.2.1⟩

theorem interpolate (f : PolyRing n) (hz : Z ⊆ {x | f.eval x ≠ 0})
    (hthin : interior Z = ∅) (h : Fills {x | f.eval x ≠ 0} Z) :
    ∃ p : PolyRing n, p ≠ 0 ∧ ∀ x ∈ Z, p.eval x = 0 := by
  apply Captured.polynomial
  intro U
  obtain ⟨G,hG,hg⟩ := boundary f
  obtain ⟨p,A,ha,h0,hp⟩ := initial U
  have hne : ∀ᶠ s in U, G (A (p s)) ≠ 0 :=
    hp.mono fun s hs => (hg _).mpr ⟨hs.1,by rw [hs.2.1]; exact hz s.2⟩
  obtain ⟨m,hm,y,φ,J,he,hy,hr,hstar,hd⟩ := clean ((hG _).comp ha) hne
  let F := A ∘ φ
  have hF : AnalyticAt ℂ F 0 := ha.comp_of_eq φ.analytic φ.zero
  have hF0 : ‖F 0‖ < 2 := by
    rw [show F 0 = A 0 from congrArg A φ.zero]
    linarith
  have he' : ∀ᶠ (s : Z) in U,
      F (y s) 0 ≠ 0 ∧ dehom (F (y s)) = s.val ∧ 1 ≤ ‖F (y s)‖ := by
    filter_upwards [hp,he] with s hs e
    rw [show F (y s) = _ from congrArg A e]
    exact ⟨hs.1,hs.2.1,hs.2.2.1⟩
  have hland : ∀ᶠ z in 𝓝 0, Star .univ z → dehom (F z) ∈ Z := by
    refine h.small hy hr (g:=dehom ∘ F) ?_
      (he'.mono fun s hs => by change dehom (F (y s)) ∈ Z; rw [hs.2.1]; exact s.2)
    filter_upwards [hF.eventually_analyticAt,hstar] with z hza hzs hJ
    obtain ⟨hv,hg⟩ := (hg (F z)).mp (hzs hJ)
    exact ⟨(analytic_dehom hv).comp hza,hg⟩
  refine ⟨m,lt_of_le_of_ne hm (fun e => ?_), tile_of_star hF ?_ he'⟩
  · obtain ⟨s,hs,hd',hs',hnb⟩ := (hp.and ((hd e).maps.and ((hy.star .univ).and
      (y.tendsto.eventually (eventually_eventually_nhds.mpr hland))))).exists
    have hmap : 𝓝 s.val ≤ map (dehom ∘ F) (𝓝 (y s)) :=
      hs.2.2.2.trans ((map_mono hd').trans_eq map_map)
    have hmem : s.val ∈ interior Z :=
      mem_interior_iff_mem_nhds.mpr (hmap (hs'.eventually.mp hnb))
    simp [hthin] at hmem
  · filter_upwards [hF.continuousAt.norm.eventually (gt_mem_nhds hF0), hstar, hland]
      with z h2 hJ hz hs
    exact ⟨le_of_lt h2, ((hg _).mp (hJ (hs.mono (Finset.subset_univ _)))).1, hz hs⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.Patch
