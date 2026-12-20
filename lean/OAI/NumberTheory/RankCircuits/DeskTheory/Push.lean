module

public import OAI.NumberTheory.RankCircuits.Config.Basic
public import OAI.NumberTheory.RankCircuits.Config.Cost

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open Config Filter
open scoped Topology NumberField

variable {S : Scene} {K α β : Type} [Field K]
variable {x y z : Config S K α} {s t : ℝ}

lemma mix_site_shift {p q r : S.Site} (h : Scene.Mix t p q r) (a b : ℝ) :
    Scene.Mix t (Scene.shift a p) (Scene.shift b q) (Scene.shift ((1-t)*a+t*b) r) := by
  cases h with
  | apt A p q =>
    simp only [← Scene.Apt.site_shift]
    rw [show ((1-t) • p + t • q) + ((1-t)*a+t*b) • Scene.up _ =
      (1-t) • (p+a • Scene.up _) + t • (q+b • Scene.up _) by module]
    exact .apt ..

lemma mix_shift_same (x : Config S K α) (t a b : ℝ) :
    Mix t (shift a x) (shift b x) (shift ((1-t)*a+t*b) x) := by
  induction x using Config.induction_on with
  | zero => simpa only [map_zero] using Mix.refl _
  | add _ _ ih ih' => simpa only [map_add] using ih.add ih'
  | record p f =>
    simp only [shift_record]
    exact .record _ (mix_site_shift (.refl ..) a b)
  | mask =>
    simp only [shift_mask]
    convert Mix.mask using 2 <;> ring

lemma mix_shift (h : Mix t x y z) (a b : ℝ) :
    Mix t (shift a x) (shift b y) (shift ((1-t)*a+t*b) z) := by
  induction h with
  | refl x => exact mix_shift_same ..
  | add _ _ ih ih' => simpa only [map_add] using ih.add ih'
  | record _ h =>
    simp only [shift_record]
    exact .record _ (mix_site_shift h a b)
  | mask =>
    simp only [shift_mask]
    convert Mix.mask using 2
    ring

lemma mix_scale (x : Config S K α) (ht : t ∈ Set.Icc 0 1) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Mix t (scale a x) (scale b x) (scale ((1-t)*a+t*b) x) := by
  induction x using Config.induction_on with
  | zero => simpa only [map_zero] using Mix.refl _
  | add _ _ ih ih' => simpa only [map_add] using ih.add ih'
  | record p f =>
    simp only [scale_record]
    apply Mix.record
    obtain ⟨A,q,rfl⟩ := Scene.exists_site p
    rw [← A.site_smul ha, ← A.site_smul hb,
      ← A.site_smul (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 hb)),
      add_smul, mul_smul, mul_smul]
    exact .apt ..
  | mask =>
    simp only [scale_mask]
    convert Mix.mask using 2 <;> ring

/-- Compatibility of `x` with a recession direction `y` and endpoint `z`.
Typically these are matching lists of records and sensors, with sites of
corresponding records in `x` and `y` adding in some apartment to give
the site in `z`. -/
def Push (x y z : Config S K α) : Prop :=
  ∀ t ∈ Set.Ioo (0:ℝ) 1, Mix t (scale (1-t)⁻¹ x) (scale t⁻¹ y) z

namespace Push

lemma mix (ht : t ∈ Set.Ioo 0 1) (h : Push (scale (1-t) x) (scale t y) z) :
    Mix t x y z := by
  have hp := ht.1
  have hq := sub_pos.mpr ht.2
  have m := h t ht
  simpa only [scale_scale (inv_pos.mpr hp).le hp.le,
    scale_scale (inv_pos.mpr hq).le hq.le, inv_mul_cancel₀ hp.ne', inv_mul_cancel₀ hq.ne',
    scale_one] using m

lemma add (h : Push x y z) {x' y' z' : Config S K α} (g : Push x' y' z') :
    Push (x+x') (y+y') (z+z') :=
  fun t ht => by simpa only [map_add] using (h t ht).add (g t ht)

private lemma mean {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (u v : ℝ) :
    (1-t) * ((1-t)⁻¹ * u) + t * (t⁻¹ * v) = u + v := by
  rw [mul_inv_cancel_left₀ (sub_pos.mpr ht.2).ne', mul_inv_cancel_left₀ ht.1.ne']

lemma along (x : Config S K α) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Push (scale s x) (scale t x) (scale (s+t) x) := by
  intro r hr
  have hp := (inv_pos.mpr hr.1).le
  have hq := (inv_pos.mpr (sub_pos.mpr hr.2)).le
  rw [scale_scale hq hs, scale_scale hp ht, ← mean hr s t]
  exact mix_scale _ ⟨hr.1.le,hr.2.le⟩ (mul_nonneg hq hs) (mul_nonneg hp ht)

lemma stationary (x : Config S K α) : Push x (scale 0 x) x := by
  simpa using along x zero_le_one le_rfl

lemma zero : Push (0 : Config S K α) 0 0 := by
  simpa using stationary (0 : Config S K α)

lemma pull (h : Push x y z) (f : β → α) : Push (pull f x) (pull f y) (pull f z) :=
  fun r hr => by simpa only [pull_scale] using (h r hr).pull f

lemma prod (h : Push x y z) {x' y' z' : Config S K β} (g : Push x' y' z') :
    Push (x.prod x') (y.prod y') (z.prod z') :=
  (h.pull _).add (g.pull _)

lemma shift (h : Push x y z) (s t : ℝ) :
    Push (shift s x) (shift t y) (shift (s+t) z) := by
  intro r hr
  rw [scale_shift, scale_shift, ← mean hr s t]
  exact mix_shift (h r hr) ..

lemma shift_left (h : Push x y z) (s : ℝ) : Push (Config.shift s x) y (Config.shift s z) := by
  simpa using h.shift s 0

lemma core (f : α → β) (s t : ℝ) :
    Push (record (K := K) (S.core s) f) (record (S.core t) f) (record (S.core (s+t)) f) := by
  intro r hr
  rw [scale_record, scale_record, Scene.smul_core (inv_pos.mpr (sub_pos.mpr hr.2)).le,
    Scene.smul_core (inv_pos.mpr hr.1).le, ← mean hr s t]
  exact .record _ (.core ..)

lemma mask (b : Band) (f : α → 𝓞 K) (s t u v : ℝ) :
    Push (mask (S := S) b f s t) (mask b f u v) (mask b f (s+u) (t+v)) := by
  intro r hr
  rw [scale_mask, scale_mask, ← mean hr s u, ← mean hr t v]
  exact .mask

end Push

variable [Finite α] [Nonempty α]

lemma fees_add (f : Fees K) (x y : Config S K α) : f.total (x+y) = f.total x + f.total y := by
  simp [Fees.total]

lemma fees_scale (f : Fees K) (x : Config S K α) (t : ℝ) : f.total (scale t x) = f.total x := by
  simp [Fees.total,Config.scale]

lemma fees_nonneg (f : Fees K) (x : Config S K α) : 0 ≤ f.total x := by
  apply Multiset.sum_nonneg
  intro r hr
  obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hr
  exact f.nonneg ..

lemma mix_fees (f : Fees K) (h : Mix t x y z) :
    f.total x = f.total y ∧ f.total x = f.total z := by
  induction h with
  | refl => exact ⟨rfl,rfl⟩
  | add _ _ a b =>
    simp only [fees_add]
    exact ⟨congrArg₂ _ a.1 b.1,congrArg₂ _ a.2 b.2⟩
  | record => exact ⟨rfl,rfl⟩
  | mask => simp [Fees.total,mask]

lemma Push.fees (h : Push x y z) (f : Fees K) :
    f.total x = f.total y ∧ f.total x = f.total z := by
  simpa only [fees_scale] using mix_fees f (h (1/2) ⟨by norm_num, by norm_num⟩)

variable [NumberField K] (C : Costs S K)

lemma cost_upper (v : Flavor K) (hx : x.Valid) :
    C.cost v x ≤ C.cost .cold x + C.fees.total x := by
  have h := le_add_of_nonneg_right (a := C.cost .cold x) (fees_nonneg C.fees x)
  cases v with
  | cold => exact h
  | fin v => exact (C.fin_le hx v).trans h
  | arch σ => exact C.arch_le hx σ

lemma cost_lower (v : Flavor K) (hx : x.Valid) :
    C.cost .cold x ≤ C.cost v x + Fintype.card (Arch K) * C.fees.total x := by
  let f (σ : Arch K) := C.cost (.arch σ) x - C.cost .cold x
  have nn := fees_nonneg C.fees x
  have h (σ) : f σ ≤ C.fees.total x := sub_le_iff_le_add'.mpr (C.arch_le hx σ)
  cases v with
  | cold => exact le_add_of_nonneg_right (by positivity)
  | fin v =>
    have p : C.cost .cold x - C.cost (.fin v) x ≤ ∑ σ, f σ := by simpa [f] using C.pf hx {v}
    refine sub_le_iff_le_add'.mp (p.trans ?_)
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun σ _ => h σ))
  | arch σ =>
    have p : 0 ≤ ∑ i, f i := by simpa [f] using C.pf hx ∅
    have e := Finset.single_le_sum (f := fun i => C.fees.total x - f i)
      (fun i _ => sub_nonneg.mpr (h i)) (Finset.mem_univ σ)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
    unfold f at e p
    linarith only [p,e,nn]

private lemma cost_ramp (v : Flavor K) (hx : x.Valid)
    (ht : 0 < t) (hh : t < 1/2) :
    (1-t) * C.cost v (scale (1-t)⁻¹ x) ≤
      (1-2*t) * C.cost v x + t * C.cost v (scale 2 x) := by
  have hp : 0 < 1-t := by linarith only [hh]
  have hq : t/(1-t) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(div_pos ht hp).le, (div_le_one hp).mpr (by linarith only [hh])⟩
  have two : (0:ℝ) ≤ 2 := by norm_num
  have m := mix_scale x hq zero_le_one two
  rw [scale_one,
    show (1 - t/(1-t))*1+t/(1-t)*2 = (1-t)⁻¹ by field_simp; ring] at m
  refine (mul_le_mul_of_nonneg_left (C.convex v hx (hx.scale two) hq m) hp.le).trans_eq ?_
  field_simp
  ring

lemma cost_push (v : Flavor K) (hx : x.Valid) (hy : y.Valid)
    (h : Push x y z) :
    C.cost v z ≤ C.cost v x + C.cost .cold y := by
  let f (t : ℝ) :=
    ((1-2*t) * C.cost v x + t * C.cost v (scale 2 x)) +
    (C.cost .cold y + t * C.fees.total y)
  have cont : Continuous f := by unfold f; fun_prop
  have tends : Tendsto f (𝓝[>] 0) (𝓝 (C.cost v x + C.cost .cold y)) := by
    rw [← show f 0 = C.cost v x + C.cost .cold y by simp [f]]
    exact (cont.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto tends
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with t ht
  have hp : t < 1 := ht.2.trans (by norm_num)
  have hq := (inv_pos.mpr ht.1).le
  have xi := hx.scale (inv_pos.mpr (sub_pos.mpr hp)).le
  have yi := hy.scale hq
  refine (C.convex v xi yi ⟨ht.1.le,hp.le⟩ (h t ⟨ht.1,hp⟩)).trans ?_
  refine add_le_add (cost_ramp C v hx ht.1 ht.2) ?_
  refine (mul_le_mul_of_nonneg_left (cost_upper C v yi) ht.1.le).trans_eq ?_
  rw [C.scale hy hq, fees_scale, mul_add, mul_inv_cancel_left₀ ht.1.ne']

omit [Finite α] [Nonempty α] [NumberField K] in
lemma good_collapse (T : Config S K α) : (scale 0 T).Good := by
  induction T using Config.induction_on <;> simp [*]

lemma cost_collapse (hx : x.Valid) {f : α → β} (hh : x.Holds 0 f)
    (T : Config S K β) :
    C.cost .cold (x + pull f (scale 0 T)) = C.cost .cold x := by
  induction T using Config.induction_on generalizing x with
  | zero => simp
  | add u g ih ik =>
    rw [map_add, map_add, ← add_assoc]
    exact (ik (hx.add ((good_pull _).mpr (good_collapse u))) hh.add).trans (ih hx hh)
  | record p g =>
    rw [scale_record, Scene.zero_smul_site, pull_record]
    exact C.free _ hx (hh.comp g)
  | mask b g =>
    rw [scale_mask, zero_mul, zero_mul, pull_mask, C.mask_zero .cold hx]
    exact C.free _ hx (hh.comp g)

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
