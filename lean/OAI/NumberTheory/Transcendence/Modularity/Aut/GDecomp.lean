module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.GReduction

/-!
# Matrix decompositions for GL₂

Bruhat, Gauss, Iwasawa and Cartan decompositions; strong approximation.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Modularity

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace G2

variable {R : Type*} [CommRing R]

theorem upper_decomp (b : B R) :
    b.val = n R (b.val 0 1 * ↑(br R b)⁻¹) * a R (tl R b) * d R (br R b) := by
  ext i j
  have hb := (mem_B ..).mp b.property
  fin_cases i <;> fin_cases j <;>
    simp [hb, -val_br]
  simp

theorem upper (g : GL (Fin 2) R) (hg : g ∈ B R) :
    ∃ x u v, g = n R x * a R u * d R v :=
  ⟨_, _, _, upper_decomp ⟨g,hg⟩⟩

variable {F : Type*} [Field F] (g : GL (Fin 2) F)

theorem bruhat (hg : g ∉ B F) :
    ∃ b ∈ B F, ∃ x, g = b * w F * n F x := by
  let x := g 1 1 / g 1 0
  refine ⟨g * n F (-x) * (w F)⁻¹, ?_, x, by simp [AddChar.map_neg_eq_inv]⟩
  rw [mem_B] at hg ⊢
  rw [Units.val_mul,val_w_inv]
  simp [mul_apply,Fin.sum_univ_two,x]
  field_simp
  simp

theorem gauss (hg : g 1 1 ≠ 0) :
    g = n F (g 0 1 / g 1 1) * a F (g.det * (Units.mk0 _ hg)⁻¹) *
      d F (Units.mk0 _ hg) * l F (g 1 0 / g 1 1) := by
  apply Units.ext
  conv => lhs; rw [eta_fin_two g.val]
  simp [-map_mul,det_fin_two]
  field_simp
  ring_nf
  simp

end G2

namespace GLq

variable (q : Nat.Primes) {m : ℕ} (g : GLq q)

theorem gauss_K0 (hm : 0 < m) (hg : g ∈ K0 q m) :
    ∃ (x y : ℚ_[q]) (u v : ℚ_[q]ˣ), ‖x‖ ≤ 1 ∧ ‖y‖ ≤ r q ^ m ∧
      ‖u.val‖ = 1 ∧ ‖v.val‖ = 1 ∧ g = n q x * a q u * d q v * l q y := by
  have hn := norm_I_11 q g (K0_anti q hm hg)
  obtain ⟨hk,hb⟩ := (mem_K0 ..).mp hg
  obtain ⟨he,hd⟩ := (mem_K ..).mp hk
  refine ⟨_,_,_,_,?_,?_,?_,?_,G2.gauss g (norm_ne_zero_iff.mp (by rw [hn]; simp))⟩
  · rw [norm_div,hn,div_one]
    exact he ..
  · rwa [norm_div,hn,div_one]
  · rw [Units.val_mul,norm_mul,hd]
    simp [hn]
  · exact hn

theorem gauss_K1 (hm : 0 < m) (hg : g ∈ K1 q m) :
    ∃ (x y : ℚ_[q]) (u v : ℚ_[q]ˣ), ‖x‖ ≤ 1 ∧ ‖y‖ ≤ r q ^ m ∧
      ‖u.val‖ = 1 ∧ ‖v.val‖ = 1 ∧ ‖v.val - 1‖ ≤ r q ^ m ∧
      g = n q x * a q u * d q v * l q y := by
  obtain ⟨x,y,u,v,hx,hy,hu,hv,rfl⟩ := gauss_K0 q g hm (K1_le_K0 _ _ hg)
  refine ⟨x,y,u,v,hx,hy,hu,hv,?_,rfl⟩
  simpa using ((mem_K1 ..).mp hg).2.2

theorem gauss_Kp (hm : 0 < m) (hg : g ∈ Kp q m) :
    ∃ (x y : ℚ_[q]) (u v : ℚ_[q]ˣ), ‖x‖ ≤ r q ^ m ∧ ‖y‖ ≤ r q ^ m ∧
      ‖u.val‖ = 1 ∧ ‖v.val‖ = 1 ∧ ‖u.val - 1‖ ≤ r q ^ m ∧ ‖v.val - 1‖ ≤ r q ^ m ∧
      g = n q x * a q u * d q v * l q y := by
  obtain ⟨x,y,u,v,_,hy,hu,hv,hvv,rfl⟩ := gauss_K1 q g hm (Kp_le_K1 _ _ hg)
  rw [Subgroup.mul_mem_cancel_right _ ((l_mem_Kp ..).mpr hy),
    Subgroup.mul_mem_cancel_right _ ((d_mem_Kp ..).mpr ⟨hv,hvv⟩), mem_Kp] at hg
  refine ⟨x,y,u,v,?_,hy,hu,hv,?_,hvv,rfl⟩
  · simpa using hg.2 0 1
  · simpa using hg.2 0 0

theorem na_perm_K1 (hm : 0 < m) (hg : g ∈ K1 q m) :
    ∃ σ : Equiv.Perm (Fin q.val), ∀ i, ∃ h ∈ K1 q m,
      g * (n q i.val * a q (πq q)) = (n q (σ i).val * a q (πq q)) * h := by
  obtain ⟨σ,hσ⟩ := na_perm_I q ⟨g,K0_anti q hm (K1_le_K0 _ _ hg)⟩
  refine ⟨σ,fun i => ?_⟩
  obtain ⟨h,_,e⟩ := hσ i
  have hc : h.val 1 0 = g 1 0 * q.val := by
    simpa [mul_apply,Fin.sum_univ_two] using congrArg (fun x : GLq q => x 1 0) e.symm
  have hd : h.val 1 1 = g 1 0 * i.val + g 1 1 := by
    simpa [mul_apply,Fin.sum_univ_two] using congrArg (fun x : GLq q => x 1 1) e.symm
  obtain ⟨_,hb,hd'⟩ := (mem_K1 ..).mp hg
  refine ⟨_,(mem_K1 ..).mpr ⟨K0_le _ _ h.property,?_,?_⟩,e⟩
  · rw [hc,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_nat ..)).trans hb
  · rw [hd,add_sub_assoc]
    refine (Padic.nonarchimedean ..).trans (max_le ?_ hd')
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_nat ..)).trans hb

private def row (i : Fin 2) := max ‖g i 0‖ ‖g i 1‖

private lemma pivot_right :
    ∃ k ∈ K q, ‖(g*k) 1 0‖ ≤ ‖(g*k) 1 1‖ ∧
      ∀ i, row q (g*k) i = row q g i := by
  rcases le_total ‖g 1 0‖ ‖g 1 1‖ with h|h
  · exact ⟨1,one_mem _,by simpa,by simp⟩
  · refine ⟨w q,w_mem_K q,?_,?_⟩
    · simpa [mul_apply,Fin.sum_univ_two]
    · simp [row,mul_apply,Fin.sum_univ_two,max_comm]

private lemma pivot_nonzero (h : ‖g 1 0‖ ≤ ‖g 1 1‖) : g 1 1 ≠ 0 := by
  intro he
  rw [he,norm_zero,norm_le_zero_iff] at h
  exact g.det.ne_zero (by simp [det_fin_two,he,h])

theorem iwasawa : ∃ b ∈ B q, ∃ k ∈ K q, g = b * k := by
  obtain ⟨w₀,hw,h,_⟩ := pivot_right q g
  let f := g * w₀
  have hf := pivot_nonzero q f h
  let y := f 1 0 / f 1 1
  have hy : ‖y‖ ≤ 1 := by
    rw [show y = _ / _ from rfl,norm_div]
    exact (div_le_one (norm_pos_iff.mpr hf)).mpr h
  have aux (b) (e : f = b * l q y) : g = b * (l q y * w₀⁻¹) := by
    rw [← mul_assoc,← e]
    simp [f]
  exact ⟨_,by simp [B,G2.mem_B,-map_mul],_,mul_mem ((l_mem_K ..).mpr hy) (inv_mem hw),
    aux _ (G2.gauss f hf)⟩

private lemma pivot_left :
    ∃ k ∈ K q, row q (k*g) 0 ≤ row q (k*g) 1 := by
  rcases le_total (row q g 0) (row q g 1) with h|h
  · exact ⟨1,one_mem _,by simpa⟩
  · exact ⟨w q,w_mem_K q, by simpa [row,mul_apply,Fin.sum_univ_two] using h⟩

theorem cartan :
    ∃ k ∈ K q, ∃ k' ∈ K q, ∃ (j : ℕ) (v : ℚ_[q]ˣ),
      g = k * a q (πq q ^ j) * k' * z q v := by
  obtain ⟨p,hp,hrow⟩ := pivot_left q g
  obtain ⟨t,ht,hc,e⟩ := pivot_right q (p*g)
  let f := p*g*t
  have hrow' : row q f 0 ≤ row q f 1 := by rw [e,e]; exact hrow
  rw [row,row,max_eq_right hc,max_le_iff] at hrow'
  let v := Units.mk0 _ (pivot_nonzero q f hc)
  let x := f 0 1 / v.val
  let y := f 1 0 / v.val
  have hv : 0 < ‖v.val‖ := norm_pos_iff.mpr v.ne_zero
  have hx : ‖x‖ ≤ 1 := (norm_div ..).trans_le ((div_le_one hv).mpr hrow'.2)
  have hy : ‖y‖ ≤ 1 := (norm_div ..).trans_le ((div_le_one hv).mpr hc)
  let u := f.det * v⁻¹ * v⁻¹
  have hu : 0 ≤ ordq q u := by
    rw [le_ordq,zpow_zero]
    dsimp only [u]
    rw [Units.val_mul,Units.val_mul, Units.val_inv_eq_inv_val,norm_mul,norm_mul,norm_inv,
      ← div_eq_mul_inv, div_le_one hv, ← div_eq_mul_inv,div_le_iff₀ hv,
      val_det_apply, det_fin_two, sub_eq_add_neg]
    refine (Padic.nonarchimedean ..).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hrow'.1 hv.le
    · rw [norm_neg,norm_mul]
      exact mul_le_mul hrow'.2 hc (norm_nonneg _) hv.le
  let j := (ordq q u).toNat
  have eu : uq q (up q u) * πq q ^ j = u := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hu, uq_up_mul]
  have eg : g = p⁻¹ * f * t⁻¹ := by simp [f,mul_assoc]
  have ef : f = n q x * a q (u*v) * d q v * l q y := by
    dsimp only [u]
    rw [inv_mul_cancel_right]
    exact G2.gauss f _
  refine ⟨p⁻¹ * n q x * a q (uq q (up q u)),
    mul_mem (mul_mem (inv_mem hp) (by simpa)) (by simp),
    l q y * t⁻¹,mul_mem (by simpa) (inv_mem ht),j,v,?_⟩
  calc
    g = _ := eg
    _ = _ := by
      rw [ef,map_mul,mul_assoc, mul_assoc, mul_assoc (n q x),
        mul_assoc (a q u), G2.a_d, mul_assoc, mul_assoc (a q u), G2.z_comm]
      conv => lhs; rw [← eu, map_mul]
      simp only [mul_assoc]

end GLq

open Filter Topology

namespace GLAd

theorem d_n (v x) : d v * n x = n (Ifd.val v⁻¹ * x) * d v := by
  apply RestrictedProduct.ext
  intro q
  simp [G2.d_n,-map_inv]

theorem a_n (u x) : a u * n x = n (Ifd.val u * x) * a u := by
  apply RestrictedProduct.ext
  intro q
  simp [G2.a_n]

theorem a_d_comm (u v) : a u * d v = d v * a u := by
  apply RestrictedProduct.ext
  intro q
  simp [G2.a_d_comm]

set_option maxHeartbeats 1200000 in
theorem iwasawa (g : GLAd) :
    ∃ x u v, ∃ k ∈ K, g = n x * a u * d v * k := by
  have h (q) : ∃ x u v k, k ∈ GLq.K q ∧
      g q = GLq.n q x * GLq.a q u * GLq.d q v * k ∧
      (g q ∈ GLq.K q → x = 0 ∧ u = 1 ∧ v = 1) := by
    by_cases h : g q ∈ GLq.K q
    · exact ⟨0,1,1,g q,h,by simp [AddChar.map_zero_eq_one],by simp⟩
    · obtain ⟨b,hb,k,hk,e⟩ := GLq.iwasawa q (g q)
      obtain ⟨x,u,v,rfl⟩ := G2.upper _ hb
      exact ⟨_,_,_,_,hk,e,fun hh => (h hh).elim⟩
  choose x u v k hk e h using h
  let x' : Af := ⟨x,g.2.mono (fun q hq => by rw [(h q hq).1]; exact zero_mem _)⟩
  let u' : Ifd := ⟨u,g.2.mono (fun q hq => by rw [(h q hq).2.1]; exact one_mem _)⟩
  let v' : Ifd := ⟨v,g.2.mono (fun q hq => by rw [(h q hq).2.2]; exact one_mem _)⟩
  let k' : GLAd := ⟨k,.of_forall hk⟩
  refine ⟨x', u', v', k', (mem_K _).mpr hk, RestrictedProduct.ext _ _ (fun q => ?_)⟩
  have mul_at (f b : GLAd) : (f * b) q = f q * b q := rfl
  rw [mul_at (n x' * a u' * d v') k', mul_at (n x' * a u') (d v'), mul_at (n x') (a u')]
  exact (e q).trans (congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) (n_apply x' q).symm (a_apply u' q).symm)
      (d_apply v' q).symm) rfl)

theorem exists_upper (g : GLAd) :
    ∃ γ : GLQr, γ.val 1 0 = 0 ∧ GLQr.ad γ * g ∈ K := by
  obtain ⟨x,u,v,k,hk,rfl⟩ := iwasawa g
  let U := Ifd.abs u
  let V := Ifd.abs v
  obtain ⟨r,hr⟩ := Af.exists_rat
    (Ifd.val (Ifd.rat U) * (Ifd.val (Ifd.rat V)⁻¹ * x))
  refine ⟨⟨G2.n ℚ (-r) * G2.a ℚ U * G2.d ℚ V, ?_⟩, by simp,?_⟩
  · change (0:ℚ) < (GeneralLinearGroup.det _).val
    rw [map_mul,map_mul,G2.det_n,G2.det_a,G2.det_d,one_mul]
    exact mul_pos (Ifd.abs_pos _) (Ifd.abs_pos _)
  · rw [GLQr.ad_eq]
    dsimp only
    rw [map_mul,map_mul,rat_n,rat_a,rat_d,map_neg,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ (d _) (n _), d_n,
      ← mul_assoc, mul_assoc _ (a _) (n _), a_n, ← mul_assoc,
      ← AddChar.map_add_eq_mul, neg_add_eq_sub,
      mul_assoc _ (d _) (a _), ← a_d_comm, ← mul_assoc, mul_assoc _ (a _) (a _),
      mul_assoc _ (d _) (d _), ← map_mul, ← map_mul]
    exact mul_mem (mul_mem (mul_mem ((n_mem_K _).mpr hr)
      ((a_mem_K _).mpr (mul_comm u _ ▸ Ifd.normalize_mem u)))
        ((d_mem_K _).mpr (mul_comm v _ ▸ Ifd.normalize_mem v))) hk

open scoped MatrixGroups

variable (N : ℕ) [NeZero N]

theorem approx_K {k : GLAd} (hk : k ∈ K) (hd : det k = 1) :
    ∃ γ : SL(2,ℤ), (GLQr.ad (GLQr.sl γ))⁻¹ * k ∈ Kp N := by
  let x : K := ⟨k,hk⟩
  have hx : (integral x).det = 1 := Ifd.injective_incl (by rwa [← det_eq,map_one])
  obtain ⟨γ,hγ⟩ := GLQr.ex_red_adSl N (red N x) (by rw [det_red,hx,map_one])
  refine ⟨γ,?_⟩
  simpa [GLQr.val_adSl] using (mem_Kp_red N ((GLQr.adSl γ)⁻¹ * x)).mpr (by simp [hγ])

theorem unit_det_ad (γ) : Ifd.unit (det (GLQr.ad γ)) = 1 := by
  rw [GLQr.det_ad]
  exact Ifd.unit_rat γ.property

theorem approximation {g : GLAd} (hg : Ifd.unit (det g) = 1) :
    ∃ γ : GLQr, (GLQr.ad γ)⁻¹ * g ∈ Kp N := by
  obtain ⟨δ,_,hk⟩ := exists_upper g
  have hdu : Ifd.unit (det (GLQr.ad δ * g)) = 1 := by simp [-GLQr.det_ad,unit_det_ad,hg]
  have hd : det (GLQr.ad δ * g) = 1 := by
    apply_fun Ifd.incl at hdu
    rwa [map_one,Ifd.incl_unit,(Ifd.abs_eq_one _).mpr (det_K hk),map_one,mul_one] at hdu
  obtain ⟨x,hx⟩ := approx_K N hk hd
  exact ⟨δ⁻¹ * GLQr.sl x, by simpa [mul_assoc]⟩

theorem closure_ad (g : GLAd) :
    g ∈ closure (Set.range GLQr.ad) ↔ Ifd.unit (det g) = 1 := by
  constructor
  · intro hg; exact closure_minimal (t := {g | Ifd.unit (det g) = 1})
      (by rintro _ ⟨γ,rfl⟩; exact unit_det_ad γ)
      (isClosed_eq (Ifd.continuous_unit.comp continuous_det) continuous_const) hg
  · intro hg
    rw [mem_closure_iff_nhds]
    intro s hs
    have h : (fun k => g * k⁻¹) ⁻¹' s ∈ 𝓝 1 :=
      (show Continuous (fun k => g * k⁻¹) from by fun_prop).continuousAt.preimage_mem_nhds (by simpa)
    obtain ⟨M,hM,hK⟩ := Kp_basis.mem_iff.mp h
    have : NeZero M := ⟨hM⟩
    obtain ⟨γ,hγ⟩ := approximation M hg
    exact ⟨_,by simpa using hK hγ,γ,rfl⟩

theorem ker_le_closure :
    det.ker ≤ GLQr.ad.range.topologicalClosure := by
  intro g hg
  exact (closure_ad g).mpr (by rw [det.mem_ker.mp hg,map_one])

theorem exists_K1 (g : GLAd) :
    ∃ γ : GLQr, ∃ k ∈ K1 N, g = GLQr.ad γ * k := by
  let u := Ifd.unit (det g)
  let z := a (Ifd.incl u)
  obtain ⟨γ,hγ⟩ := approximation N (g := g * z⁻¹) (by simp [z,u])
  exact ⟨γ,_,mul_mem (Kp_le_K1 _ hγ) ((a_mem_K1 _ _).mpr (Ifd.incl_mem u)),by simp [z,mul_assoc]⟩
