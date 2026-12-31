module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BoxChordAPI.BoxChord
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Button
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WideDisk
import OAI.AlgebraicGeometry.Langlands.Berk.IsCurve.Curve
import OAI.AlgebraicGeometry.Langlands.Berk.Inner
import OAI.AlgebraicGeometry.Langlands.TateEval
import OAI.AlgebraicGeometry.Langlands.Berk.WPSHOn.Radial

/-! # Concentric chord comparison by scaled button and a through-motion -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open AlgebraicGeometry.Langlands
open Berk Set Filter Topology

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {C : Scene S F}

private abbrev Disk (F : FieldOver R.toGround) := TateAlg Unit F.K

private abbrev X : Disk F := TateAlg.X ()



private theorem rates {ι : Type} [Finite ι] {t u : ℝ} (hu : 0 < u) (ht : u < t)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (F : FieldOver R.toGround) :
    ∃ h r : ℝ, 0 < h ∧ u*h < r ∧ ∃ c : F.K, ‖c‖ = Real.exp (-r) ∧
      ∃ n : ι → ℕ, ∀ i, d i ≤ n i*h ∧ n i*r ≤ t*d i := by
  obtain ⟨v,hv,hv'⟩ := exists_between ht
  have pv := hu.trans hv
  have : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i, ∃ n : ℕ, d i ≤ n*h ∧ n*h*v ≤ t*d i := by
    apply eventually_all.mpr; intro i
    obtain e | e := (hd i).lt_or_eq
    swap
    · exact .of_forall fun h => ⟨0,by simp [←e]⟩
    have : ∀ᶠ h in 𝓝[>] (0 : ℝ), (d i + h)*v ≤ t*d i :=
      nhdsWithin_le_nhds ((show Continuous (fun h => (d i + h)*v) by fun_prop).tendsto 0
        (ge_mem_nhds (by nlinarith)))

    filter_upwards [this,self_mem_nhdsWithin] with h hh (ph : 0 < h)
    refine ⟨⌈d i / h⌉₊,(div_le_iff₀ ph).mp (Nat.le_ceil _),
      le_trans (mul_le_mul_of_nonneg_right ?_ pv.le) hh⟩
    calc
      _ ≤ (d i / h + 1) * h :=
        mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le ph.le
      _ = _ := by rw [add_mul,div_mul_cancel₀ _ ph.ne',one_mul]
  obtain ⟨h,hh,ph⟩ := (this.and self_mem_nhdsWithin).exists
  change 0 < h at ph
  choose n hn using hh
  obtain ⟨c,hc,hc'⟩ := BLine.exists_norm_between F.K (Real.exp_pos (-(v*h))).le
    (Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_right hv ph)))
  have pos := (Real.exp_pos _).trans hc
  rw [← Real.lt_log_iff_exp_lt pos] at hc
  rw [← Real.log_lt_iff_lt_exp pos] at hc'
  refine ⟨h,-Real.log ‖c‖,ph,by linarith,c,by rw [neg_neg,Real.exp_log pos],n,
    fun i => ⟨(hn i).1,le_trans ?_ (hn i).2⟩⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem blend {a b : S.Depths} (ha : a.Native) (hb : b.Native)
    {t : ℝ} (ht : t ∈ Ioo 0 1) : Shape.Depths.Native ((1-t) • a + t • b) := by
  intro i
  have h := sub_pos.2 ht.2

  refine ⟨fun j => add_pos (mul_pos h ((ha i).pos j)) (mul_pos ht.1 ((hb i).pos j)),
    fun j => add_le_add (mul_le_mul_of_nonneg_left ((ha i).leg j) h.le)
      (mul_le_mul_of_nonneg_left ((hb i).leg j) ht.1.le),?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (ha i).cut h.le,
    mul_le_mul_of_nonneg_left (hb i).cut ht.1.le]

variable [MotionAPI]

/-- Parametrize a disk in the larger box, through an arbitrary test point
in an intermediate box, which meets only the smaller box for high parameter
depths. -/
private theorem throughDisk (button : ButtonAPI) {a b : S.Depths} {t u : ℝ}
    (ha : a.Native) (hb : b.Native) (hab : a ≤ b)
    (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 t)
    {x y : C.Strings} (hy : y ∈ C.box x ((1-t) • a + t • b)) :
    ∃ h r : ℝ, 0 < h ∧ u*h < r ∧ ∃ f : C.FlatArc (Disk F), ∃ z : Disk F →ₐ[F.K] F.K,
      f.strings z = y ∧ ‖z X‖ = Real.exp (-r) ∧
      (∀ z, f.strings z ∈ C.box x a) ∧
      (∀ z : Disk F →ₐ[F.K] F.K, ‖z X‖ ≤ Real.exp (-h) → f.strings z ∈ C.box x b) := by
  choose g e using fun i => Tags.Framed.string_surjective (x i)
  have : Framed.strings (C := C) g = x := funext e
  subst x

  obtain ⟨h,r,hh,hr,c,hc,n,hn⟩ := rates hu.1 hu.2
    (fun i => show 0 ≤ b.rung i - a.rung i from sub_nonneg.mpr (hab _ _)) F
  have rp := (mul_pos hu.1 hh).trans hr
  have cp : c ≠ 0 := norm_pos_iff.mp (hc.symm ▸ Real.exp_pos _)
  obtain ⟨s,hs,bs⟩ : ∃ s > (0 : ℝ), b ≤ Shape.Depths.const s := by
    obtain ⟨z,hz⟩ := (finite_range (Sigma.uncurry b)).bddAbove
    exact ⟨max 1 z,lt_max_of_lt_left zero_lt_one,fun i j =>
      le_max_of_le_right (hz ⟨⟨i,j⟩,rfl⟩)⟩
  obtain ⟨w,hw,hy'⟩ := button.dense g (blend ha hb ht) hy s
  let l (i) := (w i : F.K) / c ^ n i
  have hl (i) : ‖l i‖ ≤ Real.exp (-a.rung i) := by
    unfold l
    rw [norm_div,norm_pow,hc,← Real.exp_nat_mul,div_le_iff₀ (Real.exp_pos _),← Real.exp_add]
    have z : ‖(w i : F.K)‖ ≤ Real.exp (-((1-t) * a.rung i + t * b.rung i)) := hw i
    exact z.trans (Real.exp_le_exp.mpr (by linarith only [(hn i).2]))
  let W i := Ban.of F.K (Disk F) (l i • X ^ n i)
  have hWa (i) : ‖W i‖ ≤ Real.exp (-a.rung i) := by
    apply (Ban.norm_of_le _).trans
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (norm_pow_le ..) (norm_nonneg _)).trans ?_
    rw [X,TateAlg.norm_X,norm_one,one_pow,mul_one]
    exact hl i
  have hW (i) := (hWa i).trans_lt (Real.exp_lt_one_iff.mpr
    (neg_lt_zero.mpr ((ha _).pos _)))

  let v : F.FlatVec S.Rung (Disk F) := fun i => ⟨W i,(hW i).le⟩
  obtain ⟨f,hf⟩ := (FlatArc.const (C := C) g).button v hW
  simp only [FlatArc.eval_const] at hf
  have v_eval (z i) : (v.atPt z i : F.K) = l i * z X ^ n i := by
    simp [FieldOver.FlatVec.atPt,v,W]
  let z : Disk F →ₐ[F.K] F.K := TateAlg.eval _ (fun _ => c) (fun _ =>
    .of_norm_le_one (hc.le.trans (Real.exp_le_one_iff.mpr (by linarith))))
  have hz : z X = c := TateAlg.eval_X ..
  have near : C.Near (.const s) (f.strings z) y := by
    have ee : v.atPt z = w := funext fun i => Subtype.ext (by
      rw [v_eval, hz]
      exact div_mul_cancel₀ _ (pow_ne_zero _ cp))
    rw [FlatArc.strings,hf,ee]
    exact hy'.symm
  obtain ⟨f',hf',rfl⟩ := MotionAPI.perturb_flat f hs (.refl _ _) near.crossNear

  have pull (d : S.Depths) (hd : d.Native) (ds : d ≤ Shape.Depths.const s) p
      (hp : d.Button (v.atPt p)) :
      f'.strings p ∈ C.box (Framed.strings g) d := by
    have hs : C.Near (.const s) (f.strings p) (f'.strings p) := (hf'.crossNear p).near
    rw [FlatArc.strings,hf] at hs
    exact (Framed.button_near _ hd hp).trans (hs.mono ds)

  refine ⟨h,r,hh,hr,f',z,rfl,by rw [hz,hc],
    fun p => pull _ ha (hab.trans bs) p (fun i => (Ban.norm_eval_le p (W i)).trans (hWa i)),
    fun p hp => pull _ hb bs p fun i => ?_⟩
  change ‖(v.atPt p i : F.K)‖ ≤ _
  rw [v_eval, norm_mul, norm_pow]
  refine (mul_le_mul (hl i) (pow_le_pow_left₀ (norm_nonneg _) hp _)
    (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [(hn i).1])

lemma box_chord (button : ButtonAPI)
    {x : C.Strings} {a b : S.Depths} {A B t : ℝ} {u : C.Strings → ℝ}
    (ha : a.Native) (hb : b.Native) (hab : a ≤ b)
    (hu : C.FlatWS u (C.box x a))
    (hA : ∀ y ∈ C.box x a, A ≤ u y)
    (hB : ∀ y ∈ C.box x b, B ≤ u y)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∀ y ∈ C.box x ((1-t) • a + t • b), (1-t)*A+t*B ≤ u y := by
  obtain ht₀|rfl := ht.1.lt_or_eq
  swap
  · simpa using hA
  obtain ht₁|rfl := ht.2.lt_or_eq
  swap
  · simpa using hB
  intro y hy
  have cont : Continuous (fun v : ℝ => (1-v)*A+v*B) := by fun_prop

  refine le_of_tendsto ((cont.tendsto t).mono_left (nhdsWithin_le_nhds (s := Iio t))) ?_
  filter_upwards [Ioo_mem_nhdsLT ht₀] with v hv
  obtain ⟨h,r,hh,hr,f,z,rfl,hz,hf,gf⟩ := throughDisk button ha hb hab ⟨ht₀,ht₁⟩ hv hy
  have w := hu (IsCurve.disk _) f hf
  refine WPSHOn.radial (u := fun p => u (f.strings p)) (X := X)
    (d := v*h-r) (m := h+1) (w.mono ?_) hh (lt_add_one _) ?_ ?_
    ⟨hv.1,hv.2.trans ht₁⟩ z ?_
  · intro x hx
    apply mem_inner_of_finite (AlgHom.id ..) (.of_surjective _ Function.surjective_id)
    rintro ⟨⟩
    exact hx.2.trans_lt (Real.exp_lt_one_iff.mpr (by linarith))
  · exact .of_forall fun _ p _ => hA _ (hf p)
  · filter_upwards [self_mem_nhdsWithin] with b' (hh : h < b') p hp
    exact hB _ (gf _ (hp.trans_le (Real.exp_le_exp.mpr (by linarith))))
  · rw [hz]; congr 1; ring

lemma boxChordAPI (button : ButtonAPI) : BoxChordAPI := ⟨fun ha => box_chord button ha⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
