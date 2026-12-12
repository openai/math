module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VChart
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSEnergy

/-!
# Uniform variation at small hyperbolic steps

Normalization coordinates, small step lemma, and comparability of Hodge norm
on different rays.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
namespace Pairing

open H VHS Matrix Filter Topology
open scoped Matrix.Norms.Operator

variable {r n : Type} [Fintype r] [DecidableEq n] [Fintype n]
  {B : Pairing n} {F : Filtration n} {g h : Mat n}

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : E → Filtration n} {x : E}

lemma horizontal_push (hf : Horizontal f x) (hg : IsUnit g) :
    Horizontal (fun y => push g (f y)) x where
  rank p := by
    simp only [finrank_push hg]
    exact hf.rank p
  lift p := by
    let L := g.mulVecLin.toContinuousLinearMap
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨s,hs,rfl,hd⟩ := hf.lift p x hx
    exact ⟨L ∘ s, ⟨(L.analyticAt _).comp hs.hol,
      hs.mem.mono fun _ => mulVec_mem_push g⟩, rfl, fun a => by
        rw [fderiv_comp _ L.differentiableAt hs.hol.differentiableAt, L.fderiv]
        exact mulVec_mem_push g (hd a)⟩

private lemma flagify {s : Set E} (hs : IsOpen s) (hne : s.Nonempty)
    (hp : ∀ x ∈ s, B.Positive (f x)) (hf : ∀ x ∈ s, Horizontal f x) :
    ∃ a : E → Flag B.model, (∀ x ∈ s, (a x).fil = f x) ∧
      ∀ x ∈ s, Horizontal (fun y => (a y).fil) x := by
  classical
  obtain ⟨b,hb⟩ := hne
  let a x := if h : x ∈ s then (hp x h).flag else (hp b hb).flag
  have e x (hx : x ∈ s) : (a x).fil = f x := by unfold a; rw [dite_eq_left hx]; rfl
  exact ⟨a, e, fun x hx => (hf x hx).congr
    ((eventually_mem_set.mpr (hs.mem_nhds hx)).mono fun y hy => (e y hy).symm)⟩

lemma section_lowers {s : Set E} (hs : IsOpen s) (hx : x ∈ s)
    (hp : ∀ y ∈ s, B.Positive (f y)) (hf : ∀ y ∈ s, Horizontal f y)
    {p : ℤ} {t : E → (n → ℂ)} (ht : IsSection f x p t) (d : E) :
    fderiv ℂ t x d ∈ f x (p - 1) := by
  obtain ⟨a, e, h⟩ := flagify hs ⟨x,hx⟩ hp hf
  have hu : IsSection (fun y => (a y).fil) x p t :=
    ⟨ht.hol, by
      filter_upwards [ht.mem,hs.mem_nhds hx] with y hmem hy
      rwa [e y hy]⟩
  have hood : a x ∈ (a x).hood := mem_of_mem_nhds (a x).hood_mem_nhds
  have m := (h x hx).fderiv_graph_mem hood p (t x) d
  rw [← (h x hx).fderiv_graph_apply hood, (h x hx).fderiv_graph_of_section hood hu d _ rfl] at m
  rw [← e x hx, ← sub_add_cancel (fderiv ℂ t x d) ((a x).graph (a x) p (fderiv ℂ t x d))]
  exact add_mem m ((a x).pos.anti (show p-1 ≤ p by omega) ((a x).graph_mem ..))

end

variable {U : Set (Mat n)}

private lemma disc (hf : B.Positive F) (hu : U ∈ 𝓝 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ f : ℂ → Filtration n, f 0 = F →
      (∀ z, ‖z‖ < 1 → B.Positive (f z)) →
      (∀ z, ‖z‖ < 1 → Horizontal f z) →
      ∃ m ∈ U, B.Isom m ∧ push m F = f δ := by
  have near := hf.flag_near (eventually_iff.mp (hf.near_isom hu))
  obtain ⟨ε,hε,h⟩ := Flag.disc (by norm_num : (0:ℝ) < 1 / 2) (eventually_iff.mp near)
  obtain ⟨δ,hδ,hδε⟩ := exists_between (lt_min hε zero_lt_one)
  rw [lt_min_iff] at hδε
  refine ⟨δ,hδ,hδε.2,?_⟩
  intro f e hp hh
  have op : IsOpen {z : ℂ | ‖z‖ < 1} := isOpen_lt continuous_norm continuous_const
  have in0 : ‖(0:ℂ)‖ < 1 := by simp
  obtain ⟨a, ea, ha⟩ := flagify op ⟨0,in0⟩ hp hh
  have eq : a 0 = hf.flag := VHS.Flag.ext ((ea 0 in0).trans e)
  have d : ‖(δ : ℂ)‖ = δ := by simp [abs_of_pos hδ]
  obtain ⟨g,⟨m,mu,hm,em⟩,eg⟩ := h a eq
    (fun z hz => ha z (hz.trans_lt (by norm_num))) δ (by rw [d]; exact hδε.1.le)
  exact ⟨m,mu,hm,em.trans (eg.trans (ea _ (d.trans_lt hδε.2)))⟩

variable {c : ℝ} {f : (r → ℂ) → Filtration n} {z w : r → ℂ}

structure Gauge (B : Pairing n) (F G : Filtration n) (g : Mat n) : Prop where
  isom : B.Isom g
  push : Spec.push g F = G

lemma Gauge.unit {G : Filtration n} (hg : B.Gauge F G g) : IsUnit g := hg.isom.isUnit

structure Variation (B : Pairing n) (c : ℝ) (f : (r → ℂ) → Filtration n)
    (F : Filtration n) : Prop where
  ref : B.Positive F
  gauge (z : _) : High c z → ∃ g, B.Gauge F (f z) g
  horiz (z : _) : High c z → Horizontal f z

lemma Variation.pos (v : B.Variation c f F) (z : _) (hz : High c z) : B.Positive (f z) := by
  obtain ⟨g,hg⟩ := v.gauge z hz
  exact hg.push ▸ v.ref.push hg.isom

omit [Fintype r] in
lemma high_nonempty (c : ℝ) : ∃ z : r → ℂ, High c z :=
  ⟨fun _ => ⟨0,c+1⟩, fun _ => lt_add_one c⟩

lemma variation (hp : ∀ z, High c z → B.Positive (f z)) (hh : ∀ z, High c z → Horizontal f z) :
    ∃ F, B.Variation c f F := by
  obtain ⟨z,hz⟩ := high_nonempty (r := r) c
  have cv : Convex ℝ {z : r → ℂ | High c z} := by
    intro x hx y hy a b ha hb he i
    simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact convex_Ioi c (hx i) (hy i) ha hb he
  refine ⟨_,hp z hz,fun w hw => ?_,hh⟩
  obtain ⟨g,hg,e⟩ := isom_period (isOpen_high c) cv.isPreconnected hp hh hz hw
  exact ⟨g,hg,e⟩

lemma Variation.step (v : B.Variation c f F) (hu : U ∈ 𝓝 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ z w g, High c z → B.Gauge F (f z) g →
      (∀ i, ‖w i - z i‖ ≤ δ * ((z i).im - c)) →
      High c w ∧ ∃ m ∈ U, B.Gauge F (f w) (g * m) := by
  obtain ⟨δ,hδ,hδ1,step⟩ := disc v.ref hu
  refine ⟨δ,hδ,hδ1,?_⟩
  intro z w g hz hg hw
  let d := (δ : ℂ)⁻¹ • (w - z)
  let l (t : ℂ) := z + t • d
  have nd : ‖(δ : ℂ)‖ = δ := by simp [abs_of_pos hδ]
  have ld : l δ = w := by simp [l,d,smul_smul,hδ.ne']
  have bound (t : ℂ) (ht : ‖t‖ < 1) : High c (l t) := by
    intro i
    have bi : ‖d i‖ ≤ (z i).im - c := by
      unfold d
      rw [Pi.smul_apply,norm_smul,norm_inv,nd,inv_mul_le_iff₀ hδ]; exact hw i
    have bt : -(t • d i).im < (z i).im - c :=
      calc _ ≤ ‖t • d i‖ := neg_le_abs _ |>.trans (Complex.abs_im_le_norm _)
           _ ≤ ‖t‖ * ((z i).im - c) := by rw [norm_smul]; gcongr
           _ < _ := mul_lt_of_lt_one_left (sub_pos.mpr (hz i)) ht
    unfold l
    rw [Pi.add_apply,Pi.smul_apply,Complex.add_im]
    linarith
  have al (t : ℂ) : AnalyticAt ℂ l t := by unfold l; fun_prop
  have inv := hg.isom.inv
  obtain ⟨m,mu,hm,e⟩ := step (fun t => push g⁻¹ (f (l t)))
    (by rw [show l 0 = z by simp [l], ← hg.push, ← push_mul, mat_inv_mul hg.unit, push_one])
    (fun t ht => (v.pos _ (bound t ht)).push inv)
    (fun t ht => horizontal_push ((v.horiz _ (bound t ht)).comp (al t)) inv.isUnit)
  refine ⟨ld ▸ bound δ (nd.trans_lt hδ1), m,mu,hg.isom.mul hm,?_⟩
  rw [push_mul, e, ← push_mul, mat_mul_inv hg.unit, push_one, ld]

/-- Hodge length squared. -/
def lengthSq (B : Pairing n) (F : Filtration n) (x : n → ℂ) :=
  ‖star x ⬝ᵥ B.H F *ᵥ x‖

lemma lengthSq_smul (r : ℂ) (x : n → ℂ) :
    B.lengthSq F (r • x) = ‖r‖^2 * B.lengthSq F x := by
  simp [lengthSq, mulVec_smul, pow_two, mul_assoc]

open scoped ComplexOrder in
lemma Positive.length_pos (hf : B.Positive F) {x : n → ℂ} (hx : x ≠ 0) :
    0 < B.lengthSq F x :=
  norm_pos_iff.mpr (hf.posDef.dotProduct_mulVec_pos hx).ne'

lemma Gauge.length {G : Filtration n} (hg : B.Gauge F G g)
    (hf : B.Positive F) (x : n → ℂ) :
    B.lengthSq G (g *ᵥ x) = B.lengthSq F x := by
  rw [← hg.push,lengthSq,adjoint_dot,mulVec_mulVec,mulVec_mulVec,hf.H_push hg.isom]
  rfl

lemma Positive.length_near (hf : B.Positive F) :
    ∀ᶠ g in 𝓝 (1 : Mat n), ∀ x, B.lengthSq F (g *ᵥ x) ≤ 2 * B.lengthSq F x := by
  have c : Continuous (B.lengthSq F) := by unfold lengthSq; fun_prop
  have o : IsOpen {p : Mat n × (n → ℂ) | B.lengthSq F (p.1 *ᵥ p.2) < 2 * B.lengthSq F p.2} :=
    isOpen_lt (c.comp (by fun_prop)) (continuous_const.mul (c.comp continuous_snd))
  obtain ⟨U,V,ou,_,hu,hv,h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := 1)) (isCompact_sphere 0 1) o (by
      rintro ⟨_,x⟩ ⟨rfl,hx⟩
      simpa using lt_two_mul_self (hf.length_pos (x := x) (by rintro rfl; simp at hx)))
  filter_upwards [ou.mem_nhds (hu rfl)] with g hg x
  by_cases hx : x = 0
  · simp [hx,lengthSq]
  have n := norm_pos_iff.mpr hx
  have hh := h (a := (g, (‖x‖ : ℂ)⁻¹ • x)) ⟨hg,hv (by simp [norm_smul,n.ne'])⟩
  simp only [Set.mem_ofPred_eq,mulVec_smul,lengthSq_smul,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos n] at hh
  rw [mul_left_comm 2] at hh
  exact (mul_lt_mul_iff_right₀ (by positivity) |>.mp hh).le

lemma Variation.length_step (v : B.Variation c f F) :
    ∃ δ > (0 : ℝ), ∀ z w, High c z →
      (∀ i, ‖w i - z i‖ ≤ δ * ((z i).im - c)) →
      ∀ x, B.lengthSq (f z) x ≤ 2 * B.lengthSq (f w) x := by
  obtain ⟨δ,hδ,_,h⟩ := v.step (eventually_iff.mp v.ref.length_near)
  refine ⟨δ,hδ,fun z w hz hw x => ?_⟩
  obtain ⟨g,hg⟩ := v.gauge z hz
  obtain ⟨_,m,hm,ht⟩ := h z w g hz hg hw
  obtain ⟨y,rfl⟩ := mat_surj ht.unit x
  rw [ht.length v.ref, ← mulVec_mulVec, hg.length v.ref]
  exact hm y

lemma Positive.length_bounded (hf : B.Positive F) :
    ∃ C : ℝ, ∀ g : Mat n,
      (∀ x, B.lengthSq F (g *ᵥ x) ≤ 2 * B.lengthSq F x) → ‖g‖ ≤ C := by
  let q (g : Mat n) := ∑ i, B.lengthSq F (g *ᵥ Pi.single i 1)
  have cq : Continuous q := by
    unfold q lengthSq
    fun_prop
  obtain ⟨c,hc,h⟩ := (isCompact_sphere 0 1).exists_forall_le'
    cq.continuousOn (a := 0) (by
      intro g hg
      have h : ∃ i, g *ᵥ Pi.single i 1 ≠ 0 := by
        by_contra! hh
        have : g = 0 := by
          ext i j
          simpa using congrFun (hh j) i
        simp [this] at hg
      obtain ⟨i,hi⟩ := h
      exact Finset.sum_pos' (fun _ _ => norm_nonneg _) ⟨i,Finset.mem_univ _,hf.length_pos hi⟩)
  refine ⟨Real.sqrt (2 * q 1 / c),fun g hg => ?_⟩
  by_cases hn : g = 0
  · rw [hn,norm_zero]; exact Real.sqrt_nonneg _
  have n := norm_pos_iff.mpr hn
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hc]
  apply le_trans (b := q g)
  · have hh := h ((‖g‖ : ℂ)⁻¹ • g) (by simp [norm_smul,n.ne'])
    unfold q at hh ⊢
    simpa only [smul_mulVec,lengthSq_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos n, ← Finset.mul_sum, inv_pow, le_inv_mul_iff₀ (pow_pos n 2)] using hh
  · unfold q
    rw [Finset.mul_sum]
    simp_rw [one_mulVec]
    exact Finset.sum_le_sum fun i _ => hg _

private def ray (t : ℝ) (u : r → ℝ) (i : r) : ℂ :=
  Complex.I * ((t • u) i : ℂ)

omit [Fintype r] in
private lemma ray_im (t : ℝ) (u : r → ℝ) (i : r) :
    (ray t u i).im = t * u i := by simp [ray]

private lemma Variation.ray_comp (v : B.Variation c f F) {a b : r → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (x : n → ℂ) :
    (fun t => B.lengthSq (f (ray t a)) x)
      =O[atTop] (fun t => B.lengthSq (f (ray t b)) x) := by
  obtain ⟨δ,hδ,h⟩ := v.length_step
  have cv : Convex ℝ {a : r → ℝ | ∀ i, 0 < a i} :=
    fun _ hu _ hw _ _ α β e i => convex_Ioi (0 : ℝ) (hu i) (hw i) α β e
  let m u t := B.lengthSq (f (ray t u)) x
  have cmp (u w : r → ℝ) (hs : ∀ i, |w i - u i| < δ * u i) :
      m u =O[atTop] m w := by
    apply Asymptotics.isBigO_iff.mpr
    have ev : ∀ᶠ t in atTop,
        ∀ i, ‖ray t w i - ray t u i‖ < δ * ((ray t u i).im - c) := by
      rw [eventually_all]
      intro i
      filter_upwards [(tendsto_id.atTop_mul_const' (sub_pos.mpr (hs i))).eventually
        (eventually_gt_atTop (δ*c)), eventually_gt_atTop 0] with t ht ht0
      change δ*c < t * _ at ht
      rw [ray_im, ray, ray, ← mul_sub, ← Complex.ofReal_sub, norm_mul,Complex.norm_I,
        one_mul, Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul, ← mul_sub,
        Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos ht0]
      linarith only [ht]
    refine ⟨2,ev.mono fun t ht => ?_⟩
    have hi i := sub_pos.mp (pos_of_mul_pos_right ((norm_nonneg _).trans_lt (ht i)) hδ.le)
    simpa [m,lengthSq] using h _ _ hi (fun i => (ht i).le) x
  refine (cv.isPreconnected.induction₂ (fun u w => m u =Θ[atTop] m w) ?_
    (fun _ _ _ _ _ _ => Asymptotics.IsTheta.trans)
    (fun _ _ _ _ => Asymptotics.IsTheta.symm) ha hb).1
  intro u hu
  have he : ∀ᶠ w in 𝓝 u, ∀ i,
      |w i - u i| < δ * u i ∧ |u i - w i| < δ * w i := by
    rw [eventually_all]
    intro i
    refine Eventually.and ?_ ?_ <;>
      apply (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds <;>
      simpa using mul_pos hδ (hu i)
  exact (he.mono fun w hw => ⟨cmp u w (fun i => (hw i).1),
    cmp w u (fun i => (hw i).2)⟩).filter_mono nhdsWithin_le_nhds

variable {N : r → Mat n}

lemma Logs.shift_diff (h : B.Logs N) (z d : r → ℂ) :
    fderiv ℂ (shift N) z d = shift N z * pencil N d := by
  have a : HasFDerivAt (fun w => shift N (w-z)) (pencilL N) z :=
    HasFDerivAt.comp (g := shift N) (g' := pencilL N) (f := fun w => w - z) _ (by rw [sub_self]; exact deriv_shift_zero N)
      ((hasFDerivAt_id z).sub_const z)
  have b := a.const_mul (shift N z)
  simp_rw [← h.shift_add, add_sub_cancel] at b
  exact DFunLike.congr_fun b.fderiv d

def mvEval (x : n → ℂ) : Mat n →L[ℂ] (n → ℂ) :=
  LinearMap.toContinuousLinearMap
  { toFun := (· *ᵥ x)
    map_add' := fun _ _ => add_mulVec ..
    map_smul' := fun _ _ => smul_mulVec .. }

lemma Logs.horizontal (h : B.Logs N) (hl : ∀ i, Lowers (N i) F) (z : r → ℂ) :
    Horizontal (fun w => push (shift N w) F) z where
  rank p := Eventually.of_forall fun w => by
    rw [finrank_push (shift_unit ..),finrank_push (shift_unit ..)]
  lift p := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨mvEval x ∘ shift N, ⟨((mvEval x).analyticAt _).comp (analytic_shift N z),
      Eventually.of_forall fun w => mulVec_mem_push _ hx⟩,rfl,fun a => ?_⟩
    erw [fderiv_comp _ (mvEval x).differentiableAt (analytic_shift N z).differentiableAt,
      (mvEval x).fderiv,ContinuousLinearMap.comp_apply,h.shift_diff]
    change (_ * pencil N a) *ᵥ x ∈ _
    rw [← mulVec_mulVec]
    apply mulVec_mem_push
    rw [pencil,sum_mulVec]
    exact Submodule.sum_mem _ (fun i _ => by rw [smul_mulVec]; exact Submodule.smul_mem _ _ (hl i p x hx))

end Pairing

open scoped Matrix.Norms.Operator

theorem RayControl.assemblyStep : RayControl := by
  intro r n _ _ _ _ B N F _ h hl hp a b ha hb x
  obtain ⟨c,hc⟩ := hp
  have pos z (hz : High c z) : B.Positive (push (shift N z) F) := by
    have e : z = (fun i => ((z i).re : ℂ)) + (fun i => Complex.I * (z i).im) := by
      funext i; apply Complex.ext <;> simp
    rw [e,h.shift_add,push_mul]
    exact (hc _ hz).push (h.isom_shift _)
  obtain ⟨_,v⟩ := Pairing.variation pos (fun z _ => h.horizontal hl z)
  apply Asymptotics.IsBigO.of_norm_left
  apply Asymptotics.IsBigO.of_norm_right
  exact v.ray_comp ha hb x

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
