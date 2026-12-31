module

public import OAI.NumberTheory.Langlands.WeightMonodromy.JetsScalar
import OAI.ArithmeticGeometry.Langlands.MatchingDepthBounds
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Length law for scalar slots

Physical prism principle:
the ordinary reading appears inside the order-one fibre by the ghost rule.
To show equality, use exact degree via vertical clipping and the full product
at low energy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Reed

open ArithmeticGeometry.Langlands

open MT Analysis.Langlands.Square Mesh MeasureTheory NumberField Vox AinfOrder
open scoped Echo.Console

variable {p : ℕ} [Fact p.Prime] {K : GField} {B : Bank} {mode : Mode} {O : Optic B p mode}
variable (R : Reed O)
local notation "T" => AinfOrder p K

/-- Playable scalar with prescribed length multiplier. -/
structure Degree (x : T) (d : ℝ) : Prop where
  play : Playable x
  len {f} : Strip p f → (R.listenAt K x f).len = d * ∫ z, f z ∂rays

variable [Echo.Console B]
variable {x y : AinfOrder p K} {d e : ℝ} {f : Image}

lemma degree_one (K : GField) : R.Degree (1 : AinfOrder p K) 0 where
  play := .one p K
  len hf := by rw [listenAt, slot_one _ _ hf, run_bot, Echo.len_bot, zero_mul]

variable {R} in
lemma Degree.mul (hx : R.Degree x d) (hy : R.Degree y e) : R.Degree (x*y) (d+e) where
  play := hx.play.mul hy.play
  len hf := by rw [len_mul _ hf hx.play hy.play, hx.len hf, hy.len hf, add_mul]

variable {R} in
lemma Degree.pow (hx : R.Degree x d) (n : ℕ) : R.Degree (x^n) (n*d) := by
  induction n with
  | zero => simpa using R.degree_one K
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul hx

lemma degree_p (K : GField) : R.Degree (p : AinfOrder p K) (Module.finrank ℚ K) where
  play := .nat_p p K
  len {f} hf := by
    have e := R.slot_p K hf 1
    rw [pow_one] at e
    rw [listenAt, e, ← Vox.size, R.sea_size K hf, Nat.cast_one, mul_one]

lemma len_prod {ι : Type*} (s : Finset ι) (u : ι → T) (h : ∀ i ∈ s, Playable (u i))
    (hf : Strip p f) :
    (R.listenAt K (∏ i ∈ s, u i) f).len = ∑ i ∈ s, (R.listenAt K (u i) f).len := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(R.degree_one K).len hf]
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert ha, Finset.sum_insert ha, R.len_mul hf h.1 (.prod _ _ h.2), ih h.2]

/-- Low energy suffices, by vertical stationarity. -/
lemma degree_of_low (hx : Playable x) {b : ℝ} (hb : 0 < b)
    (low : ∀ f, Strip p f → EnergyLE f b → (R.listenAt K x f).len = d * ∫ z, f z ∂rays) :
    R.Degree x d := by
  refine ⟨hx, ?_⟩
  intro f hf
  obtain ⟨a,c,hband⟩ := hf.support
  let δ := b / Real.exp (-a)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨t,_,ht⟩ := hf.bound
  obtain ⟨n,hn⟩ := exists_nat_gt (t/δ)
  have hc : TopLE f (n*δ) := ht.mono fun _ hu => hu.trans ((div_lt_iff₀ hd).mp hn).le
  clear ht hn
  induction n generalizing f with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hc
    apply low f hf
    filter_upwards [hc] with z hz
    exact (mul_nonpos_of_nonneg_of_nonpos (radius_pos _).le hz).trans hb.le
  | succ n ih =>
    let g : Image := fun z => min (f z) δ
    have gz : ∀ᵐ z ∂rays, 0 ≤ g z := hf.nonneg.mono fun _ h => le_min h hd.le
    have gl : g ≤ᵐ[rays] f := .of_forall (fun _ => min_le_left ..)
    have gt : TopLE g δ := .of_forall (fun _ => min_le_right ..)
    have ge := gt.energy hd.le (hband.weaken gz gl) (a := a) (fun _ h => h.1)
    rw [show Real.exp (-a) * δ = b by unfold δ; field_simp] at ge
    have hg := hf.smaller (hf.of_le (hf.meas.min aemeasurable_const) gz gl) gl
    have hp := hf.peel hd.le
    have pc : TopLE (peel δ f) (n*δ) := by
      filter_upwards [hc] with z hz
      rw [Nat.cast_succ, add_mul, one_mul] at hz
      exact max_le (sub_le_iff_le_add.mpr hz) (by positivity)
    have e : g + peel δ f = f := by
      ext z
      change min (f z) δ + max (f z - δ) 0 = _
      grind
    have k := Echo.Cuts.split (R.listenAt K x f) hd.le
    rw [R.listen_trim hf hx hg.toFrame hd.le (.of_forall fun _ => rfl),
      R.listen_drop hf hx hd.le, low g hg ge,
      ih hp (hband.weaken hp.nonneg (hf.peel_le hd.le)) pc, ← mul_add,
      ← integral_add' hg.integrable hp.integrable, e] at k
    linarith

variable {R} in
lemma Degree.like (hx : R.Degree x d) (hy : Playable y) {r : ℚ} (hr : 0 < r)
    (he : boxSlice p x r = boxSlice p y r) : R.Degree y d := by
  apply R.degree_of_low hy (mul_pos (show 0 < (r:ℝ) by exact_mod_cast hr) (L_pos p))
  intro f hf hg
  rw [← hx.len hf, listenAt, listenAt,
    R.slot_slice_eq hf hx.play hy ⟨hr, fun _ => hg⟩ he]

section Prism

variable [BoxBranchAPI]

/-- Ordinary vox at an embedding, captured at the finite level by W3. -/
def ray (σ : K →+* Cp p) (f : Image) : Echo B.geo (𝓞 K) :=
  (R.note f).run (integerMap σ).toAddMonoidHom

variable (σ : K →+* Cp p)

lemma ray_le (hf : Strip p f) : R.ray σ f ≤ R.listenAt K (branch p σ 0) f := by
  have b := BoxBranchAPI.branch σ 0
  let e := (eval p σ 0).codRestrict (unitBall _) b.eval_le
  let u := e.toAddMonoidHom
  let θ := (Ainf.theta p (Cp p)).toAddMonoidHom
  have eu : u.comp (mic p K) = (integerMap σ).toAddMonoidHom :=
    DFunLike.ext _ _ fun _ => Subtype.ext (eval_right ..)
  have l (t : T) : u.comp (rail (AinfC p) t) = (AddMonoidHom.mulLeft (e t)).comp θ := by
    apply DFunLike.ext; intro a
    change e (a • t) = e t * _
    rw [Algebra.smul_def, map_mul, mul_comm]
    congr 1
    apply Subtype.ext
    change eval p σ 0 _ = (Ainf.theta p _ a : Cp p)
    rw [eval_left, Ainf.thetaIterate_zero]
  rw [ray, ← eu, ← run_pull]
  apply ((R.well K hf).upper (R.clef hf (.branch σ 0)) _ _ _)
  · obtain ⟨n,h⟩ := R.listen hf
    refine ⟨n, le_amp _ ?_⟩
    intro i
    rw [← pull_comp, l, pull_comp, ← acts]
    exact (pull_mono _ (R.stable hf _)).trans h
  · have hu : u.comp (.mulLeft (branch p σ 0)) = 0 := by
      apply DFunLike.ext
      intro a
      exact Subtype.ext ((b.dvd _).mp (dvd_mul_right _ _))
    rw [mem_ann, acts, ← pull_comp, hu, pull_zero]

variable [O.OK]

omit [BoxBranchAPI] in
lemma ray_len (hf : Strip p f) : (R.ray σ f).len = ∫ z, f z ∂rays := by
  obtain ⟨m,_,hm⟩ := hf.energy_bound
  obtain ⟨n,hn⟩ := exists_nat_gt (m / L p)
  let A := Sample.ofField σ n
  have h : OFit mode A f :=
    hf.fit A fun _ => hm.mono fun _ hz => hz.trans ((div_lt_iff₀ (L_pos p)).mp hn).le
  have k : (R.ray σ f).Rep (Sample.refract σ n).toAddMonoidHom (O.plain A f) :=
    ⟨Sample.refract_surjective σ n, (O.laws.glass_plain A).nonneg h,
      (R.read hf A h _ _ (fun _ => rfl)).symm⟩
  rw [← k.details.lon_eq, (O.laws.glass_plain A).lon_eq h, Nat.cast_one, one_mul]

lemma prism_len_zero (hf : Strip p f) (hb : EnergyLE f (L p)) :
    (R.listenAt K (branch p σ 0) f).len = ∫ z, f z ∂rays := by
  have le (τ : K →+* Cp p) := (R.ray_len τ hf).ge.trans (Echo.len_mono (R.ray_le τ hf))
  refine ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun τ _ => le τ)).mp ?_ σ (Finset.mem_univ _)).symm
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul,
    ← (R.degree_p K).len hf,
    ← R.len_prod Finset.univ (fun τ => branch p τ 0) (fun _ _ => .branch _ 0) hf]
  have prod := BoxBranchAPI.product p K 0
  rw [neg_zero, zpow_zero] at prod
  have h : Shade mode p f 1 := ⟨zero_lt_one, fun _ => by simpa using hb⟩
  rw [listenAt, listenAt,
    R.slot_slice_eq hf (.nat_p p K) (.prod Finset.univ (fun τ => branch p τ 0) (fun _ _ => .branch _ 0)) h]
  unfold boxSlice
  trans boxPair ((p:T) - boxScale p T 1) (boxScale p T 1)
  · apply boxPair_congr
    simp
  exact le_antisymm (boxPair_mono prod.dvd dvd_rfl) (boxPair_mono prod.symm.dvd dvd_rfl)

lemma degree_branch_zero : R.Degree (branch p σ 0) 1 :=
  R.degree_of_low (.branch σ 0) (L_pos p) fun _ hf hb => by
    rw [R.prism_len_zero σ hf hb, one_mul]

lemma degree_branch (j : ℤ) : R.Degree (branch p σ j) 1 where
  play := .branch σ j
  len {f} hf := by
    have e := (BoxBranchAPI.branch σ 0).phi (-j)
    rw [zero_sub, neg_neg] at e
    rw [← R.listen_slide hf _ (.branch σ 0) (.branch σ j) e,
      (R.degree_branch_zero σ).len (hf.shift _), integral_slide]

lemma prism_eq (hf : Strip p f) : R.listenAt K (branch p σ 0) f = R.ray σ f := by
  refine (Echo.eq_of_le_len (R.ray_le σ hf) ?_).symm
  rw [R.ray_len σ hf, (R.degree_branch_zero σ).len hf, one_mul]

end Prism

section Words

variable (σ : K →+* Cp p)

lemma word_add (w v) (d e) :
    word σ (w+v) (d+e) = word σ w d * word σ v e := by
  simp only [word, Multiset.map_add, Multiset.prod_add, pow_add]
  ring

lemma word_cons (a) (w) (d) :
    word σ (a ::ₘ w) d = letter σ a * word σ w d := by simp [word,mul_assoc]

lemma word_dvd {w v} {d e} (h : w ≤ v) (g : d ≤ e) :
    word σ w d ∣ word σ v e := by
  obtain ⟨v,rfl⟩ := exists_add_of_le h
  obtain ⟨e,rfl⟩ := exists_add_of_le g
  rw [word_add]
  exact dvd_mul_right ..

variable [BoxBranchAPI]

lemma play_word (w) (d) : Playable (word σ w d) := by
  induction w using Multiset.induction_on with
  | empty => simpa [word] using (Playable.nat_p p K).pow d
  | cons a w h => rw [word_cons]; exact Playable.mul (.branch _ _) h

variable [O.OK]

lemma degree_letter (a) : R.Degree (letter σ a) 1 := R.degree_branch ..

lemma degree_word (w) (d : ℕ) :
    R.Degree (word σ w d) (w.card + d * (Module.finrank ℚ K : ℝ)) := by
  induction w using Multiset.induction_on with
  | empty => simpa [word] using (R.degree_p K).pow d
  | cons a w h =>
    rw [word_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_comm _ 1, add_assoc]
    exact (R.degree_letter σ a).mul h

end Words

/-- Cofactor inclusion. -/
lemma slot_split (hf : Strip p f) (hx : Playable x) (hy : Playable y)
    {r : ℚ} (hr : 0 ≤ r) (m : boxScale p T r ∈ boxPair x y) :
    R.slot K (MT.spend mode p r f) (x*y) ≤ R.slot K f x ⊔ R.slot K f y := by
  rw [← R.slot_spend hf (hx.mul hy) hr]
  apply (R.slot_stable hf (hx.mul hy)).span _ m
  intro z hz
  rcases hz with h | h
  · subst z
    rw [R.slot_mul hf hx hy]
    exact le_sup_right
  · have : z = y := h
    rw [this, mul_comm, R.slot_mul hf hy hx]
    exact le_sup_left

lemma slot_coprime (hf : Strip p f) (hx : Playable x) (hy : Playable y)
    (h : IsCoprime x y) :
    R.slot K f (x*y) = R.slot K f x ⊔ R.slot K f y := by
  refine le_antisymm ?_ (sup_le
    (R.slot_dvd hf (hx.mul hy) (dvd_mul_right ..))
    (R.slot_dvd hf (hx.mul hy) (dvd_mul_left ..)))
  have m : boxScale p T 0 ∈ boxPair x y :=
    (boxScale_zero p T).symm ▸ mem_boxPair.mpr h
  have l := R.slot_split hf hx hy (r:=0) le_rfl m
  rwa [← R.slot_spend hf (hx.mul hy) le_rfl, boxScale_zero, one_smul] at l

end OAI.NumberTheory.Langlands.WeightMonodromy.Reed
