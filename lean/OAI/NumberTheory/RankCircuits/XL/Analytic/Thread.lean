module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Near

/-!
# Radicals on a convex domain

Elementary monodromy for taking roots of holomorphic functions.
If locally possible, it's globally possible. First prove existence
in a neighborhood of any line segment, chaining determinations over
short segments. Then normalize at a basepoint for global gluing.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

open UpperHalfPlane
open OAI.NumberTheory.Transcendence.Exponential.ME.Modular
open Filter Topology
open scoped Manifold

variable {n : ℕ} {s : Set ℂ} {f g : ℂ → ℂ}

lemma root_scale (hn : n ≠ 0) (hs : IsOpen s) (hc : IsPreconnected s)
    (hf : AnalyticOnNhd ℂ f s) (hg : AnalyticOnNhd ℂ g s)
    (he : Set.EqOn (f^n) (g^n) s) :
    ∃ c : ℂ, c^n = 1 ∧ Set.EqOn f (c • g) s := by
  rcases s.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · exact ⟨1,one_pow _,fun _ h => h.elim⟩
  have hζ := Complex.isPrimitiveRoot_exp n hn
  generalize (Complex.exp _) = ζ at hζ
  have h : ∀ᶠ z in 𝓝[≠] a, ∃ i : Fin n, f z = ζ ^ (i:ℕ) * g z := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hs.mem_nhds ha)] with z hz
    have e : f z ^ n = g z ^ n := he hz
    by_cases h : g z = 0
    · rw [h,zero_pow hn] at e
      exact ⟨⟨0,Nat.pos_of_ne_zero hn⟩,by rw [h,mul_zero]; exact eq_zero_of_pow_eq_zero e⟩
    have : NeZero n := ⟨hn⟩
    obtain ⟨i,hi,hj⟩ := hζ.eq_pow_of_pow_eq_one (ξ := f z/g z)
      (by rw [div_pow,e,div_self (pow_ne_zero _ h)])
    exact ⟨⟨i,hi⟩,(div_eq_iff h).mp hj.symm⟩
  obtain ⟨i,hi⟩ := frequently_exists.mp h.frequently
  exact ⟨ζ ^ (i:ℕ), by rw [pow_right_comm,hζ.pow_eq_one,one_pow],
    hf.eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_const.mul hg) hc ha hi⟩

def Rootable (n : ℕ) (f : ℂ → ℂ) (s : Set ℂ) : Prop :=
  ∃ g, AnalyticOnNhd ℂ g s ∧ Set.EqOn (g^n) f s

lemma Rootable.mono (h : Rootable n f s) {t} (e : t ⊆ s) : Rootable n f t := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨g,hg.mono e,he.mono e⟩

lemma Rootable.union (hn : n ≠ 0) (hs : IsOpen s) {t} (ht : IsOpen t)
    (hc : IsPreconnected (s ∩ t)) (u : Rootable n f s) (v : Rootable n f t) :
    Rootable n f (s ∪ t) := by
  classical
  obtain ⟨g,hg,eg⟩ := u
  obtain ⟨k,hk,ek⟩ := v
  obtain ⟨c,hc,e⟩ := root_scale hn (hs.inter ht) hc
    (hg.mono Set.inter_subset_left) (hk.mono Set.inter_subset_right)
    (fun _ h => (eg h.1).trans (ek h.2).symm)
  let G := s.piecewise g (c • k)
  have l : Set.EqOn G g s := Set.piecewise_eqOn ..
  have r : Set.EqOn G (c • k) t := by
    intro z hz
    by_cases h : z ∈ s
    · exact (l h).trans (e ⟨h,hz⟩)
    exact Set.piecewise_eq_of_notMem _ _ _ h
  refine ⟨G,?_,?_⟩
  · rintro z (h|h)
    · exact (hg z h).congr (l.symm.eventuallyEq_of_mem (hs.mem_nhds h))
    · exact (analyticAt_const.mul (hk z h)).congr
        (r.symm.eventuallyEq_of_mem (ht.mem_nhds h))
  · rintro z (h|h)
    · rw [Pi.pow_apply,l h]
      exact eg h
    · rw [Pi.pow_apply,r h,Pi.smul_apply,smul_eq_mul,mul_pow,hc,one_mul]
      exact ek h

def Tube (n : ℕ) (f : ℂ → ℂ) (x y : ℂ) : Prop :=
  ∃ u, IsOpen u ∧ Convex ℝ u ∧ Rootable n f u ∧ x ∈ u ∧ y ∈ u

lemma Tube.step (hn : n ≠ 0) (L : ℝ →ᵃ[ℝ] ℂ) (a b c : ℝ)
    (h : Tube n f (L a) (L b)) (k : Tube n f (L b) (L c)) :
    Tube n f (L a) (L c) := by
  obtain ⟨u,ou,cu,ru,ha,hb⟩ := h
  obtain ⟨v,ov,cv,rv,hb',hc⟩ := k
  have e : L '' Set.uIcc a c ⊆ u ∪ v := by
    rintro _ ⟨x,hx,rfl⟩
    rcases Set.uIcc_subset_uIcc_union_uIcc (b := b) hx with hx | hx
    · exact Or.inl ((cu.affine_preimage L).segment_subset ha hb (by rwa [segment_eq_uIcc]))
    · exact Or.inr ((cv.affine_preimage L).segment_subset hb' hc (by rwa [segment_eq_uIcc]))
  obtain ⟨r,hr,d⟩ := (isCompact_uIcc.image L.continuous_of_finiteDimensional).exists_thickening_subset_open
    (ou.union ov) e
  exact ⟨_, Metric.isOpen_thickening, ((convex_uIcc a c).affine_image L).thickening r,
    (Rootable.union hn ou ov (cu.inter cv).isPreconnected ru rv).mono d,
    Metric.self_subset_thickening hr _ ⟨a,Set.left_mem_uIcc,rfl⟩,
    Metric.self_subset_thickening hr _ ⟨c,Set.right_mem_uIcc,rfl⟩⟩

lemma tube_connected (hn : n ≠ 0) (hs : Convex ℝ s)
    (hl : ∀ z ∈ s, Tube n f z z) {x y} (hx : x ∈ s) (hy : y ∈ s) :
    Tube n f x y := by
  let L : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap x y
  have h : IsLocallyConstant (fun t : unitInterval => Tube n f (L 0) (L t)) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro t
    obtain ⟨u,o,c,r,m,_⟩ := hl (L t) (hs.mapsTo_lineMap hx hy t.prop)
    refine ⟨_,o.preimage (L.continuous_of_finiteDimensional.comp continuous_subtype_val),
      m, fun t' m' => propext ⟨fun h => Tube.step hn L 0 t' t h ⟨u,o,c,r,m',m⟩,
        fun h => Tube.step hn L 0 t t' h ⟨u,o,c,r,m,m'⟩⟩⟩
  have e : Tube n f x x = Tube n f x y := by
    simpa [L] using h.apply_eq_of_preconnectedSpace 0 1
  exact e ▸ hl x hx

lemma root_of_local (hn : n ≠ 0) (hs : Convex ℝ s) (ho : IsOpen s)
    (hl : ∀ z ∈ s, Tube n f z z) {x} (hx : x ∈ s) (hfx : f x ≠ 0) :
    Rootable n f s := by
  classical
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (f x) (Nat.pos_of_ne_zero hn)
  have hc' : c ≠ 0 := fun e => hfx (by rw [← hc,e,zero_pow hn])
  have ext (y) (hy : y ∈ s) :
      ∃ u g, IsOpen u ∧ Convex ℝ u ∧ AnalyticOnNhd ℂ g u ∧ Set.EqOn (g^n) f u ∧
        g x = c ∧ x ∈ u ∧ y ∈ u := by
    obtain ⟨u,o,h,⟨g,a,e⟩,mx,my⟩ := tube_connected hn hs hl hx hy
    have eg : g x ^ n = f x := e mx
    have ng : g x ≠ 0 := fun t => hfx (by rw [← eg,t,zero_pow hn])
    refine ⟨u,(c / g x) • g,o,h,analyticOnNhd_const.mul a,?_,div_mul_cancel₀ _ ng,mx,my⟩
    intro z hz
    rw [Pi.pow_apply,Pi.smul_apply,smul_eq_mul,mul_pow,div_pow,hc,eg,div_self hfx,one_mul]
    exact e hz
  choose! u g o h a e b mx my using ext
  have compare {y z} (hy : y ∈ s) (hz : z ∈ s) : Set.EqOn (g y) (g z) (u y ∩ u z) := by
    obtain ⟨d,_,ed⟩ := root_scale hn ((o y hy).inter (o z hz))
      ((h y hy).inter (h z hz)).isPreconnected
      ((a y hy).mono Set.inter_subset_left) ((a z hz).mono Set.inter_subset_right)
      (fun _ m => (e y hy m.1).trans (e z hz m.2).symm)
    have hd := ed ⟨mx y hy,mx z hz⟩
    rw [b y hy,Pi.smul_apply,b z hz,smul_eq_mul] at hd
    have de : d = 1 := mul_right_cancel₀ hc' (by rw [one_mul,← hd])
    rwa [de,one_smul] at ed
  refine ⟨fun y => g y y, fun y hy => (a y hy y (my y hy)).congr ?_, fun y hy => e y hy (my y hy)⟩
  filter_upwards [ho.mem_nhds hy, (o y hy).mem_nhds (my y hy)] with z hz hz'
  exact compare hy hz ⟨hz',my z hz⟩

lemma tube_order (hn : n ≠ 0) {x : ℂ} (hf : AnalyticAt ℂ f x) (m : ℕ)
    (h : analyticOrderAt f x = (m*n : ℕ)) : Tube n f x x := by
  obtain ⟨g,hg,hx,e⟩ := hf.analyticOrderAt_eq_natCast.mp h
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (g x) (Nat.pos_of_ne_zero hn)
  let k := fun z => (z - x)^m * (c * Complex.exp (Complex.log (g z / g x) / n))
  have ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have ak : AnalyticAt ℂ k x :=
    ((analyticAt_id.sub analyticAt_const).pow _).mul (analyticAt_const.mul
      ((((hg.div analyticAt_const hx).clog (by rw [Pi.div_apply,div_self hx]; exact Complex.one_mem_slitPlane)).div
        analyticAt_const ne).cexp))
  have ek : ∀ᶠ z in 𝓝 x, (k^n) z = f z := by
    filter_upwards [e,hg.continuousAt.eventually_ne hx] with z he hz
    unfold k
    rw [Pi.pow_apply,mul_pow,mul_pow,← Complex.exp_nat_mul,mul_div_cancel₀ _ ne,
      Complex.exp_log (div_ne_zero hz hx),hc,mul_div_cancel₀ _ hx,← pow_mul,he,smul_eq_mul]
  obtain ⟨r,hr,d⟩ := Metric.mem_nhds_iff.mp (ak.eventually_analyticAt.and ek)
  exact ⟨_,Metric.isOpen_ball,convex_ball x r,⟨k, fun _ h => (d h).1, fun _ h => (d h).2⟩,
    Metric.mem_ball_self hr,Metric.mem_ball_self hr⟩

open Complex

lemma proportional (hn : n ≠ 0) {F G : ℍ → ℂ} (hF : MDiff F) (hG : MDiff G)
    (he : F^n = G^n) :
    ∃ c : ℂ, c^n = 1 ∧ F = c • G := by
  obtain ⟨c,hc,h⟩ := root_scale hn isOpen_upperHalfPlaneSet
    (convex_halfSpace_im_gt 0).isPreconnected (anOn hF) (anOn hG)
    (fun _ _ => congrFun he _)
  exact ⟨c,hc,funext fun z => by simpa using h z.im_pos⟩

lemma root_holo (hn : n ≠ 0) {F : ℍ → ℂ} (hF : MDiff F) (hF₀ : F ≠ 0)
    (h : ∀ z, ∃ m : ℕ, ord z F = (m*n : ℕ)) :
    ∃ G : ℍ → ℂ, MDiff G ∧ G^n = F := by
  obtain ⟨x,hx⟩ : ∃ x, F x ≠ 0 := not_forall.mp (fun e => hF₀ (funext e))
  have hl (z) (hz : z ∈ upperHalfPlaneSet) : Tube n (F ∘ ofComplex) z z := by
    obtain ⟨m,e⟩ := h ⟨_,hz⟩
    exact tube_order hn (anOn hF z hz) m e
  obtain ⟨g,a,e⟩ := root_of_local hn (convex_halfSpace_im_gt 0) isOpen_upperHalfPlaneSet hl
    x.im_pos (by simpa using hx)
  refine ⟨fun z => g z, UpperHalfPlane.mdifferentiable_iff.mpr
    (a.differentiableOn.congr (fun _ hz => ?_)), funext fun z => ?_⟩
  · rw [Function.comp_apply,ofComplex_apply_of_im_pos hz]
  · simpa using e z.im_pos

lemma horizontal_value {L : Subfield X} {x} (hn : n ≠ 0) (hx : Horiz L n x)
    {w} (hw : XPlace w) :
    ∃ y ∈ L, y ≠ 0 ∧ w x = w y ^ n := by
  obtain ⟨y,hy,e⟩ := hx.unit w hw
  have yn : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hn,div_zero,map_zero] at e
    exact zero_ne_one e
  rw [map_div₀,map_pow,div_eq_one_iff_eq (pow_ne_zero n (w.pos yn).ne')] at e
  exact ⟨y,hy,yn,e⟩

lemma light_root {L : Subfield X} {x} (hn : n ≠ 0) (hx : Horiz L n x) (hl : Light x) :
    ∃ F : ℍ → ℂ, MDiff F ∧ F^n = face x := by
  apply root_holo hn hl.holo (hl.face_ne hx.ne)
  intro z
  obtain ⟨m,h,e⟩ := hl.spot_pow hx.ne z
  obtain ⟨y,_,yn,ey⟩ := horizontal_value hn hx (spot_place z)
  obtain ⟨i,hi⟩ := spot_range z yn
  rw [e,hi,← zpow_natCast,← zpow_natCast (tint ^ i),← zpow_mul] at ey
  have eq : (m : ℤ) = i * n :=
    (zpow_right_strictAnti₀ tint_pos tint_lt).injective ey
  obtain ⟨k,hk⟩ : n ∣ m := Int.natCast_dvd_natCast.mp (by rw [eq]; exact dvd_mul_left ..)
  exact ⟨k,by rw [h,hk,Nat.mul_comm]⟩

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
