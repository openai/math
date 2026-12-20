module
public import OAI.NumberTheory.RankCircuits.EC.Sampling
public import OAI.NumberTheory.RankCircuits.EC.Regular

/-!
# Maximum modulus on an open disk

The metric of a regular section is bounded by its values towards
the edge. Requires standard (good) metric in a finite world.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Filter Topology

lemma World.exists_between (w : World) {a b : ℝ} (ha : 0 < a) (h : a < b) :
    ∃ z, a < w.v z ∧ w.v z < b := by
  obtain ⟨c,u⟩ : ∃ c, 1 < w.v c := by
    cases w with
    | inf g => exact ⟨2,by mist only⟩
    | @fin p e => exact ⟨(p.val:ℂ)⁻¹,by mist only [p.prop.one_lt]⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (w.v c) (one_lt_div ha |>.mpr h)
  have n0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; rw [pow_zero] at hn; exact u.not_gt hn)
  rw [div_pow,lt_div_iff₀ (pow_pos ha _)] at hn
  obtain ⟨m,l,r⟩ := exists_mem_Ico_zpow (pow_pos ha n) u
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ (m+1)) n0

  refine ⟨z,?_⟩
  rw [←pow_lt_pow_iff_left₀ ha.le (w.v.nonneg _) n0.ne',
    ←pow_lt_pow_iff_left₀ (w.v.nonneg _) (ha.trans h).le n0.ne',←map_pow,hz,map_zpow₀]
  refine ⟨r,?_⟩
  rw [zpow_add_one₀ (zero_lt_one.trans u).ne']
  exact (mul_le_mul_of_nonneg_right l (w.v.nonneg _)).trans_lt (by rwa [mul_comm])

lemma Model.exists_between (E : Model) (w : World) [Mist.Ultra w.v]
    {a b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (h : a < b) :
    ∃ P, a < E.rho w P ∧ E.rho w P < b := by
  obtain ⟨z,l,r⟩ := w.exists_between (a := max a (b/2)) (b := b)
    (by mist only [hb]) (by mist only [h,hb])
  obtain ⟨P,np,x⟩ := E.T.x_surj (z⁻¹ ^ 2)
  have m := E.rho_x w np
  rw [x] at m
  exact ⟨P,by mist only [m,l,r,hb1,hb]⟩

namespace Geo

variable (E : Geo) (w : World)

def rim (r : ℝ) : Filter Z := comap (fun x ↦ E.rho w (pr x)) (𝓝[<] r)

lemma rim_lim (r) : Tendsto (fun x ↦ E.rho w (pr x)) (E.rim w r) (𝓝 r) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds

lemma rim_lt (r) : ∀ᶠ x in E.rim w r, E.rho w (pr x) < r := tendsto_comap self_mem_nhdsWithin

lemma rim_gt {r a} (h : a < r) : ∀ᶠ x in E.rim w r, a < E.rho w (pr x) :=
  E.rim_lim w r (lt_mem_nhds h)

variable [Mist.Ultra w.v] {r : ℝ}

lemma rim_neBot (hr : 0 < r) (hr1 : r ≤ 1) : (E.rim w r).NeBot := by
  apply comap_neBot_iff.mpr
  intro s hs
  obtain ⟨a,l,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
  obtain ⟨P,b⟩ := E.exists_between w hr hr1 l
  exact ⟨P.up,h (by simpa only [pr_up,Set.mem_Ioo] using b)⟩

lemma rim_delta (good : E.slack w = 1) {P} (hp : E.rho w P < r) (Q) :
    ∀ᶠ x in E.rim w r, E.delta w (P-Q) ≤ E.delta w (pr x - Q) := by
  rcases lt_or_ge (E.rho w Q) r with h|h
  · filter_upwards [E.rim_gt w h,E.rim_gt w hp] with x a b
    mist only [a,b,good,World.loss_ultra w 2]
  · filter_upwards [E.rim_lt w r] with x a
    mist only [a,h,hp,good]

variable {d : ℤ} {z : Z} {f : Z → ℂ}

lemma rim_sec (good : E.slack w = 1) (hf : E.T.Sec d z f)
    {x} (hx : E.rho w (pr x) < r) :
    ∀ᶠ y in E.rim w r,
      w.v (f x) / E.weight w d z x ≤ w.v (f y) / E.weight w d z y := by
  obtain ⟨P,c,hc,e⟩ := E.cost_bound_factor w hf
  filter_upwards [eventually_all.mpr (fun i ↦ E.rim_delta w good hx (P i))] with y h
  rw [e,e]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ ↦ E.delta_nonneg ..) (fun i _ ↦ h i)) hc

lemma cost_constant (good : E.slack w = 1) (hf : E.T.Sec d z f)
    (hn : ∀ x, E.rho w (pr x) < r → f x ≠ 0)
    {x y} (hx : E.rho w (pr x) < r) (hy : E.rho w (pr y) < r) :
    w.v (f x) / E.weight w d z x = w.v (f y) / E.weight w d z y := by
  obtain ⟨P,c,_,e⟩ := E.cost_bound_factor w hf
  rw [e,e]
  refine congrArg (c * ·) (Finset.prod_congr rfl (fun i hi ↦ ?_))
  have far : r ≤ E.rho w (P i) := by
    by_contra! lt
    obtain ⟨u,hu⟩ := pr_surjective (P i)
    apply hn u (by rwa [hu])
    rw [←E.cost_zero w d z u,e,Finset.prod_eq_zero hi (by simp [hu]),mul_zero]
  mist only [hx,hy,far,good]

lemma rim_regular (good : E.slack w = 1)
    (hf : E.T.Regular d z {x | E.rho w (pr x) < r} f) {x} (hx : E.rho w (pr x) < r) :
    ∀ᶠ y in E.rim w r,
      w.v (f x) / E.weight w d z x ≤ w.v (f y) / E.weight w d z y := by
  obtain ⟨k,t,n,b,hn,hb,e⟩ := hf
  filter_upwards [E.rim_sec w good hn hx,E.rim_lt w r] with y h hy
  rw [(e x hx).2,(e y hy).2,E.weight_add,E.weight_add] at h
  mist +canonProp only [h,(e x hx).1,E.cost_constant w good hb (fun u hu ↦ (e u hu).1) hx hy]

end Geo

lemma Theta.Regular.divide_sigma {T : Theta} {d z f S}
    (hf : T.Regular d z S f) (hs : 0 ∈ S) (h0 : f 0 = 0) :
    ∃ g, T.Regular (d-1) z S g ∧ ∀ x ∈ S, f x = T.sigma x * g x := by
  obtain ⟨k,t,n,b,hn,hb,e⟩ := hf
  obtain ⟨m,hm,eq⟩ := hn.divide_psi (a := 0) (by rw [neg_zero,(e 0 hs).2,h0,zero_mul])
  refine ⟨fun x ↦ m x / b x,⟨k,t,m,b,hm.adjust (by abel) (by abel),hb,
    fun x hx ↦ ⟨(e x hx).1,(div_mul_cancel₀ _ (e x hx).1).symm⟩⟩,fun x hx ↦ ?_⟩
  rw [←mul_div_assoc, eq_div_iff (e x hx).1, ←(e x hx).2,eq,Theta.psi_zero_left]

namespace Geo

variable (E : Geo) (w : World) [Mist.Ultra w.v]
  (good : E.slack w = 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
  {d : ℤ} {z : Z} {f : Z → ℂ}

include good hr hr1

lemma schwarz (hf : E.T.Regular d z {x | E.rho w (pr x) < r} f)
    (h0 : f 0 = 0) {B : ℝ}
    (b : ∀ᶠ x in E.rim w r, w.v (f x) / E.weight w d z x ≤ B)
    {x} (hx : E.rho w (pr x) < r) :
    w.v (f x) / E.weight w d z x ≤ B * (E.rho w (pr x) / r) := by
  have := E.rim_neBot w hr hr1
  obtain ⟨g,hg,e⟩ := hf.divide_sigma (by simpa) h0
  let v y := w.v (g y) / E.weight w (d-1) z y
  have m y (hy : E.rho w (pr y) < r) :
      w.v (f y) / E.weight w d z y = E.rho w (pr y) * v y := by
    have a := E.weight_sub w d 1 z 0 y
    rw [sub_zero,weight_zero,Int.cast_one,one_mul] at a
    rw [e y hy,map_mul,metric]
    mist only [good,a]
  have t : r * v x ≤ B := by
    apply le_of_tendsto ((E.rim_lim w r).mul_const (v x))
    filter_upwards [E.rim_regular w good hg hx,b,E.rim_lt w r] with y h l hy
    rw [m y hy] at l
    exact (mul_le_mul_of_nonneg_left h (E.rho_nonneg ..)).trans l
  mist -zeta only [m x hx,t,hr]

lemma ell_schwarz {g : Pt → ℂ} (hg : E.T.Ell {P | E.rho w P < r} g) (h0 : g 0 = 0) {B : ℝ}
    (b : ∀ P, E.rho w P < r → w.v (g P) ≤ B) {P} (hp : E.rho w P < r) :
    w.v (g P) ≤ B * (E.rho w P / r) := by
  obtain ⟨x,rfl⟩ := pr_surjective P
  simpa using E.schwarz w good hr hr1 hg.regular (by simpa) (B := B) (by
    filter_upwards [E.rim_lt w r] with y hy; simpa using b _ hy) hp

lemma ell_lipschitz {g : Pt → ℂ} (hg : E.T.Ell {P | E.rho w P < r} g) {B : ℝ}
    (b : ∀ P, E.rho w P < r → w.v (g P) ≤ B) {P Q} (hp : E.rho w P < r) (hq : E.rho w Q < r) :
    w.v (g P - g Q) ≤ B * (E.rho w (P-Q) / r) := by
  have add (X) (h : E.rho w X < r) : E.rho w (X+Q) < r := by mist only [h,hq]
  have e := E.ell_schwarz w good hr hr1
    ((hg.translate Q (s' := {P | E.rho w P < r}) add).sub (E.T.ell_const (g Q))) (by simp)
    (B := B) (fun X h ↦ by mist only [b Q hq,b _ (add X h)]) (P := P-Q) (by mist only [hp,hq])
  simpa using e

end Geo
end OAI.NumberTheory.RankCircuits.EC
