module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.FiniteExperiment
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.SliceField
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Gluing

/-!
# Arrays from finite-place experiments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology _root_.MeasureTheory
open scoped ENNReal Pointwise

/-- The prices with phases s. -/
def prices {I : Type} (s : I → ℝ) := fun i => Real.exp (s i)

lemma prices_pos {I : Type} (s : I → ℝ) (i) : 0 < prices s i := Real.exp_pos _

lemma prices_log {I : Type} {z : I → ℝ} (hz : ∀ i, 0 < z i) :
    prices (fun i => Real.log (z i)) = z :=
  funext fun i => Real.exp_log (hz i)

namespace FiniteExperiment
variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable (E : FiniteExperiment D) {I J : Type} [Finite I]

/-- A field-array realization of the edges of the experiment, ignoring loops. -/
def Fields (x : I → ℝ) (ω : (E.atPrice x).space) (v : I → I → SliceField D) : Prop :=
  ∀ i j, i ≠ j → (v i j).Realizes (x i) (x j) ((E.atPrice x).S i j ω)

def arrays : Arrays ℝ (SliceField D) where
  possible s v := ∃ ω, E.Fields (prices s) ω v

lemma possible (s : I → ℝ) (v) :
    E.arrays.possible s v ↔ ∃ ω, E.Fields (prices s) ω v :=
  Iff.rfl

lemma possible_log {x : I → ℝ} (hx : ∀ i, 0 < x i) (v) :
    E.arrays.possible (fun i => Real.log (x i)) v ↔ ∃ ω, E.Fields x ω v := by
  rw [possible, prices_log hx]

variable [AtPrime D] {x : I → ℝ}

lemma continuous_score (hx : ∀ i, 0 < x i) {i j} (hij : i ≠ j)
    {f : D → ℝ} (hf : NTest univ f) : Continuous ((E.atPrice x).score i j f) :=
  (E.ordinary.good x hx).continuous_score hij (hf.finite_allowed ..)

/-- We can choose fields continuously (unique off loops). -/
lemma fields (hx : ∀ i, 0 < x i) :
    ∃ v, Continuous v ∧ ∀ ω, E.Fields x ω (v ω) := by
  have h (i j : I) : ∃ v, Continuous v ∧
      ∀ ω, i ≠ j → SliceField.Realizes (v ω) (x i) (x j) ((E.atPrice x).S i j ω) := by
    by_cases hij : i = j
    · exact ⟨fun _ => Classical.ofNonempty, continuous_const, fun _ hn => (hn hij).elim⟩
    have e (ω) : ∃ v, SliceField.Realizes v (x i) (x j) ((E.atPrice x).S i j ω) := by
      have hm := (E.ordinary.good x hx).local_edge hij ω
      rw [finite_allowed] at hm
      apply SliceField.exists_realizes hm.loc (hx _) (hx _)
      intro t
      simpa [Fiber,sliceMass] using E.branched.totals x hx i j hij ω _ t.property
    choose v hv using e
    exact ⟨v, SliceField.continuous_of_pairing (hx i) (hx j) (fun f hf =>
      (E.continuous_score hx hij hf).congr (fun ω => hv ω f hf)), fun ω _ => hv ω⟩
  choose v hv hv' using h
  exact ⟨_,continuous_pi (fun i => continuous_pi (fun j => hv i j)),
    fun ω i j => hv' i j ω⟩

lemma transform (hx : ∀ i, 0 < x i) {y : I → ℝ} (hy : ∀ i, 0 < y i)
    {ω v} (h : E.Fields x ω v) {c : ℝ} (hc : 0 < c) (a : I → D)
    (ha : ∀ i, y i * scale (a i) = c * x i) :
    ∃ η, E.Fields y η (fun i j => (v i j).rot (a i) (a j)) := by
  obtain ⟨η,hη⟩ := E.ordinary.transform_support hx hy c hc a ha ω
  refine ⟨η, fun i j hij f hf => ?_⟩
  rw [SliceField.pairing_rot _ _ _ _ _ hf.continuous, ha, ha,
    SliceField.pairing_scale _ _ _ hc.le]
  have htest : NTest univ (liftTest (a i)⁻¹ (a j)⁻¹ f) := by
    have : ∀ a b : D, NTest univ (liftTest a b f) := by
      intro a b
      simpa [finite_allowed] using (hf.finite_allowed 0 0).liftTest a b one_ne_zero
        (p' := 0) (q' := 0) (by simp) (by simp)
    exact this _ _
  rw [← h i j hij _ htest]
  have := hη i j hij _ (htest.finite_allowed ..)
  rw [liftTest_comp,inv_mul_cancel,inv_mul_cancel,liftTest_one] at this
  exact this

lemma rescale (hx : ∀ i, 0 < x i) {y : I → ℝ} (hy : ∀ i, 0 < y i)
    {ω v} (h : E.Fields x ω v) {c : ℝ} (hc : 0 < c) (ha : ∀ i, y i = c * x i) :
    ∃ η, E.Fields y η v := by
  have he (y : SliceField D) : y.rot 1 1 = y := (SliceField.rotations D).one y
  simpa only [he] using E.transform hx hy h hc (fun _ => 1) (fun i => by rw [scale_one,mul_one,ha])

lemma restricts [Finite J] {z : J → ℝ} (hx : ∀ i, 0 < x i)
    (a : I ↪ J) (ha : ∀ i, z (a i) = x i) {e v ω η}
    (he : E.Fields z ω e) (hv : E.Fields x η v)
    (h : ∀ i j, (E.atPrice z).S (a i) (a j) ω = (E.atPrice x).S i j η) :
    Restricts e a v := by
  intro i j hij
  have hm := he _ _ (a.injective.ne hij)
  rw [ha, ha, h] at hm
  exact SliceField.realizes_unique (hx _) (hx _) hm (hv _ _ hij)

lemma fields_closed (hx : ∀ i, 0 < x i) :
    IsClosed {p : (E.atPrice x).space × _ | E.Fields x p.1 p.2} := by
  unfold Fields SliceField.Realizes
  simp only [ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun hij =>
    isClosed_iInter fun f => isClosed_iInter fun hf => ?_
  exact isClosed_eq ((E.continuous_score hx hij hf).comp continuous_fst)
    (SliceField.continuous_pairing continuous_const continuous_const
      (by fun_prop) hf.hasCompactSupport)

lemma good : E.arrays.Good where
  closed s := by
    have h := isClosedMap_snd_of_compactSpace _ (E.fields_closed (prices_pos s))
    convert h using 1
    ext
    simp [possible]
  exists_array s := by
    obtain ⟨v,-,hv⟩ := E.fields (prices_pos s)
    exact ⟨_,Classical.ofNonempty,hv _⟩
  translate := by
    rintro _ _ s e ⟨ω,h⟩ t
    exact E.rescale (prices_pos s) (prices_pos _) h (Real.exp_pos t) (fun i => Real.exp_add ..)
  restrict := by
    rintro _ _ _ _ s t e v ⟨ω,h⟩ a ha hv
    have hh (i) : prices t (a i) = prices s i := congrArg Real.exp (ha i)
    obtain ⟨η,hη⟩ := E.ordinary.restrict (prices_pos t) a hh ω
    refine ⟨η,fun i j hij => ?_⟩
    rw [← hv i j hij, hη, ← hh, ← hh]
    exact h _ _ (a.injective.ne hij)
  glue := by
    rintro _ _ _ _ _ _ s t u v ⟨η,hu⟩ ⟨ζ,hv⟩ a b hd z ha hb
    have ha' (i) : prices z (a i) = prices s i := congrArg Real.exp (ha i)
    have hb' (j) : prices z (b j) = prices t j := congrArg Real.exp (hb j)
    obtain ⟨ω,h₁,h₂⟩ := E.ordinary.join (prices_pos z) a b ha' hb' hd η ζ
    obtain ⟨e,-,he⟩ := E.fields (prices_pos z)
    exact ⟨_, ⟨ω,he ω⟩, E.restricts (prices_pos s) a ha' (he ω) hu h₁,
      E.restricts (prices_pos t) b hb' (he ω) hv h₂⟩

lemma check (hx : ∀ i, 0 < x i) {ω v} (h : E.Fields x ω v)
    {i j} (hij : i ≠ j) {f} (hf : NTest univ f) :
    (v j i).pairing (x j) (x i) (checkTest f) = (v i j).pairing (x i) (x j) f := by
  have hh := hf.finite_allowed (x i) (x j)
  rw [← h _ _ hij.symm _ (hh.checkTest.mono (subset_univ _)), ← h _ _ hij _ hf]
  exact (E.ordinary.good x hx).check_score hij hh ω

lemma fuse_unit (F : FusionResult) (hx : ∀ i, 0 < x i) {ω v} (h : E.Fields x ω v)
    (i j) (hij : i ≠ j) (hi : x i = 1) (hj : x j = 1) :
    ∃ l : kerTime D, ∀ k, k ≠ i → k ≠ j →
      v j k = (v i k).rot (l : D) 1 ∧ v k j = (v k i).rot 1 (l : D) := by
  obtain ⟨l,hl⟩ := F E x hx i j hij hi hj ω
  refine ⟨l, fun k hki hkj => ?_⟩
  have he : v k j = (v k i).rot 1 (l : D) := by
    apply SliceField.pairing_ext (hx k) (hx j)
    intro f hf
    rw [SliceField.pairing_rot _ _ _ _ _ hf.continuous, ← h _ _ hkj _ hf,
      scale_one,scale_ker,mul_one,mul_one]
    have e : liftTest (1:D)⁻¹ (l:D)⁻¹ f = (fun x => f (x * (l:D))) := by
      funext x; simp [liftTest]
    rw [e,hj,← hi]
    exact (hl k hki hkj f hf).trans
      (h _ _ hki _ ((hf.comp (Homeomorph.mulRight (l:D)).isProperMap).mono (subset_univ _)))
  refine ⟨?_,he⟩
  -- Rotate i, then use reversal.
  classical
  let a : I → D := Function.update (fun _ => 1) i (l : D)
  obtain ⟨η,hη⟩ := E.transform hx hx h zero_lt_one a (by
    intro k
    by_cases hk : k = i
    · simp [a, hk]
    · simp [a,hk])
  apply SliceField.pairing_ext (hx j) (hx k)
  intro f hf
  have eq := E.check hx hη hki.symm hf
  simp only [a,Function.update_self,Function.update_of_ne hki] at eq
  rw [← E.check hx h hkj.symm hf, he,hj,← hi]
  exact eq

lemma fusion (F : FusionResult) : E.arrays.Fusion (SliceField.rotations D) where
  good := E.good
  rotate := by
    rintro _ _ s _ ⟨ω,h⟩ a
    refine E.transform (prices_pos s) (prices_pos _) h zero_lt_one a ?_
    intro i
    simp [prices,scale,← Real.exp_add]
  fuse := by
    rintro _ _ s _ he i j hij hs
    obtain ⟨ω,h⟩ := E.good.translate he (-(s i))
    exact E.fuse_unit F (prices_pos _) h i j hij (by simp [prices]) (by simp [prices,hs])
  reverse := by
    rintro s e v ⟨ω,h⟩ ⟨η,hη⟩ he
    apply SliceField.pairing_ext (prices_pos s true) (prices_pos s false)
    intro f hf
    rw [← E.check (prices_pos _) h (by decide) hf, he,
      E.check (prices_pos _) hη (by decide) hf]

end FiniteExperiment

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
