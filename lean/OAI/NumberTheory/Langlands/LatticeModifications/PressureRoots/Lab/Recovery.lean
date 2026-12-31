module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Lab
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Recovery of pressure uniformly

Compacting the larger windows clause of `force:growing`.
`Recovery` is a version **without ultrafilters** — manifestly uniform
in budgets, anchor exhaustion tier and precision, for finite assays.

Derivation: uniformize game quantifiers (allowed spans of arbitrarily good
precision) within a single countably incomplete ultrafilter;
then by compactness patch over all ultrafilters.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Lab
open Filter _root_.MeasureTheory
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type}
  (L : Lab S p)
  (r : Station I l y)
  (a : Badges)
  (tier : ℕ → Set (ArrayPose (r.poses a)))

def sample (s : Span I) := { L.assay r a .joint s with tier := tier }

/-- Like `Uniform` but in terms of tier instead of bank. -/
def Sampled (q : Filter I) (v : ℝ) : Prop :=
  ∀ c, 0 < c → ∀ ε > 0, ∃ xs, ∀ s, L.Allowed r a q s →
    (L.sample r a tier s).Hits q xs c (v - ε)

/-- Accuracy specified by a finite parameter n. -/
def Guard (n : ℕ) (i : I) (W T : ℝ) : Prop :=
  0 < W ∧ n ≤ W ∧ ((L.tests r a).minDuration i W ≤ T ∨
    0 < T ∧ ∀ b : a,
      |(Fintype.card (r.micro i b).Leaf : ℝ) * (W / (T / (r.micro i b).M^2))| ≤
        (n + 1 : ℝ)⁻¹)

/-- Attainment through these heights in this actual test. -/
def Recovers (i) (xs : Finset (r.poses a i)) (c d W T : ℝ) : Prop :=
  ∀ h ∈ Set.Icc c W,
    let y := ((L.tests r a).test i W T).total (fun _ => h) xs
    Integrable y L.prob ∧ (∀ ω, h * d ≤ y ω) ∧ h * d ≤ ∫ ω, y ω ∂L.prob

/-- Finite recovery certificate. Array at i, tier and budget both bounded
by n, successful through **all** heights from c through the horizon, for
**every** span of accuracy n (guard). -/
structure Found (n : ℕ) (i) (c d : ℝ) (xs : Finset (r.poses a i)) : Prop where
  poses : ∀ x ∈ xs, ⟨i,x⟩ ∈ tier n
  budget : xs.card * (r.mass a i * (r.s i).weight a) ≤ n * r.unit L.gears a i
  success (W T) : L.Guard r a n i W T → L.Recovers r a i xs c d W T

def Recovery (q : Filter I) (v : I → ℝ) : Prop :=
  ∀ c, 0 < c → ∀ ε > 0, ∃ n, ∀ᶠ i in q, ∃ xs, L.Found r a tier n i c (v i - ε) xs

variable {L r a tier}
  {q : Filter I} {U : UFrame I} {v : ℝ}

lemma Guard.weaker {m n i W T} (g : L.Guard r a n i W T) (le : m ≤ n) :
    L.Guard r a m i W T := by
  refine ⟨g.1,le_trans (by exact_mod_cast le) g.2.1,g.2.2.imp_right fun ⟨t,b⟩ =>
    ⟨t,fun _ => (b _).trans (inv_anti₀ ?_ ?_)⟩⟩
  · positivity
  · exact_mod_cast Nat.succ_le_succ le

lemma Allowed.guard {s} (h : L.Allowed r a q s) (n) :
    ∀ᶠ i in q, L.Guard r a n i (s.W i) (s.T i) := by
  have hw := h.grows.eventually (eventually_ge_atTop (n : ℝ))
  rcases h.long with z|z
  · exact hw.mono fun i hi => ⟨h.positive i,hi,.inl (z i)⟩
  have b := eventually_all.mpr fun x => (z.ratio x).abs.eventually
    (ge_mem_nhds (a := (n + 1 : ℝ)⁻¹) (by rw [abs_zero]; positivity))
  filter_upwards [hw,z.pos,b] with i w t b
  exact ⟨h.positive i,w,.inr ⟨t,b⟩⟩

private lemma diagonal_ok (P : I → ℝ → ℝ → Prop)
    (h : ∀ s, L.Allowed r a U.f s → ∀ᶠ i in U.f, P i (s.W i) (s.T i))
    {k : I → ℕ} (hk : Tendsto k U.f atTop)
    {W T : I → ℝ} (z : ∀ᶠ i in U.f, L.Guard r a (k i) i (W i) (T i)) :
    ∀ᶠ i in U.f, P i (W i) (T i) := by
  -- Patch W off a U-large set. If the first duration condition holds
  -- along U, patch T off a U-large set as well.
  let W' i := max (W i) 1
  have wp i : 0 < W' i := lt_max_of_lt_right zero_lt_one
  have we : W' =ᶠ[U.f] W := by
    filter_upwards [z,hk.eventually (eventually_ge_atTop 1)] with i g b
    exact max_eq_left ((show (1 : ℝ) ≤ k i by exact_mod_cast b).trans g.2.1)
  have t : Tendsto (fun i => (k i : ℝ)) U.f atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  have wg : Tendsto W' U.f atTop :=
    tendsto_atTop_mono' _ (z.mono fun i g => g.2.1.trans (le_max_left ..)) t
  by_cases b : ∀ᶠ i in U.f, (L.tests r a).minDuration i (W i) ≤ T i
  · let T' i := max (T i) ((L.tests r a).minDuration i (W' i))
    filter_upwards [h ⟨W',T'⟩ ⟨wp,wg,.inl fun _ => le_max_right ..⟩,we,b] with i x e le
    change P i (W' i) (T' i) at x
    simpa [T',e,le] using x
  have z' := (z.and (Ultrafilter.eventually_not.mpr b)).mono fun i x =>
    x.1.2.2.resolve_left x.2
  have hf : FlatDuration r a U.f ⟨W',T⟩ := by
    refine ⟨z'.mono fun _ => And.left, fun x => ?_⟩
    refine squeeze_zero_norm' ?_ (tendsto_atTop_add_const_right _ 1 t).inv_tendsto_atTop
    filter_upwards [z',we] with i zi e
    simpa only [Real.norm_eq_abs, e, Pi.inv_apply] using zi.2 x
  filter_upwards [h ⟨W',T⟩ ⟨wp,wg,.inr hf⟩,we] with i x e
  simpa [e] using x

theorem through_guard [U.CI] (P : I → ℝ → ℝ → Prop)
    (h : ∀ s, L.Allowed r a U.f s → ∀ᶠ i in U.f, P i (s.W i) (s.T i)) :
    ∃ n, ∀ᶠ i in U.f, ∀ W T, L.Guard r a n i W T → P i W T := by
  by_contra z
  simp only [not_exists, ← Ultrafilter.eventually_not, not_forall, exists_prop] at z
  obtain ⟨k,hk,e⟩ := U.diagonal z
  obtain ⟨W,e⟩ := U.eventually_exists.mp (e.mono fun i hi => hi _ le_rfl)
  obtain ⟨T,e⟩ := U.eventually_exists.mp e
  have hp := diagonal_ok P h hk (e.mono fun _ => And.left)
  obtain ⟨i,x,g,ng⟩ := (hp.and e).exists
  exact ng x

lemma Found.weaken {n m i c d d' xs} (h : L.Found r a tier n i c d xs)
    (mono : Monotone tier) (hc : 0 < c) (hn : n ≤ m) (le : d' ≤ d) :
    L.Found r a tier m i c d' xs := by
  refine ⟨fun x hx => mono hn (h.poses _ hx), h.budget.trans ?_, fun W T g u hu => ?_⟩
  · gcongr
  obtain ⟨i',x,y⟩ := h.success W T (g.weaker hn) u hu
  have b := mul_le_mul_of_nonneg_left le (hc.trans_le hu.1).le
  exact ⟨i',fun ω => b.trans (x ω), b.trans y⟩

lemma Recovery.sampled (h : L.Recovery r a tier q (fun _ => v)) :
    L.Sampled r a tier q v := by
  intro c hc ε hε
  obtain ⟨n,z⟩ := h c hc ε hε
  let xs i := Classical.epsilon (L.Found r a tier n i c (v-ε))
  have z' : ∀ᶠ i in q, L.Found r a tier n i c (v-ε) (xs i) :=
    z.mono fun _ => Classical.epsilon_spec
  refine ⟨xs,fun s hs => ⟨⟨n,n,z'.mono fun i e => ⟨e.poses,e.budget⟩⟩,?_⟩⟩
  filter_upwards [hs.guard n,z'] with i g e u hu
  obtain ⟨i',x,y⟩ := e.success _ _ g u hu
  exact ⟨i',fun | .eval ω => x ω | .total => y⟩

private lemma span_exists (L : Lab S p) (r : Station I l y) (a : Badges)
    (U : UFrame I) [U.CI] : ∃ s, L.Allowed r a U.f s := by
  obtain ⟨k,hk⟩ := UFrame.CI.exists_tendsto U
  have hw := tendsto_atTop_add_const_right _ (1 : ℝ) (tendsto_natCast_atTop_atTop.comp hk)
  obtain ⟨_,h⟩ := (L.allowed r a (by intro i; dsimp; positivity) hw).exists
  exact ⟨_,h⟩

lemma Sampled.recovery [U.CI] (h : L.Sampled r a tier U.f v) (mono : Monotone tier) :
    L.Recovery r a tier U.f (fun _ => v) := by
  intro c hc ε hε
  obtain ⟨xs,g⟩ := h c hc ε hε
  obtain ⟨n,hn⟩ := through_guard (U := U) (fun i => L.Recovers r a i (xs i) c (v-ε))
    (fun s hs => (g s hs).2.mono fun i hi u hu =>
      ⟨(hi u hu).1,fun ω => (hi u hu).2 (.eval ω), (hi u hu).2 .total⟩)
  obtain ⟨s,hs⟩ := span_exists L r a U
  obtain ⟨m,K,b⟩ := (g s hs).1
  obtain ⟨k,hk⟩ := exists_nat_gt K
  refine ⟨k+m+n,?_⟩
  filter_upwards [hn,b] with i e b
  refine ⟨_,fun x hx => mono (by omega) (b.1 _ hx), b.2.trans ?_, fun _ _ G => e _ _
    (G.weaker (by omega))⟩
  change K * r.unit L.gears a i ≤ _
  refine mul_le_mul_of_nonneg_right (hk.le.trans ?_) (by positivity)
  exact_mod_cast (show k ≤ k + m + n by omega)

lemma pin_budget {q : Filter I} [q.NeBot]
    (P : ℕ → I → Prop) (mono : Monotone P)
    (h : ∀ U : UFrame I, U.f ≤ q → ∃ n, ∀ᶠ i in U.f, P n i) :
    ∃ n, ∀ᶠ i in q, P n i := by
  by_contra h0
  let M (n) := q ⊓ 𝓟 {i | ¬P n i}
  have hm : Antitone M := fun _ _ le => inf_le_inf le_rfl <|
    principal_mono.mpr fun i => mt (mono le i)
  let R := iInf M
  have : Nonempty I := q.nonempty_of_neBot
  have : R.NeBot := iInf_neBot_of_directed hm.directed_ge fun n =>
    frequently_iff_neBot.mp (not_eventually.mp fun hn => h0 ⟨n,hn⟩)
  let U : UFrame I := ⟨.of R⟩
  have le (n) : U.f ≤ M n := (Ultrafilter.of_le R).trans (iInf_le _ _)
  obtain ⟨n,hn⟩ := h U ((le 0).trans inf_le_left)
  have x : ∀ᶠ i in U.f, ¬P n i := le_principal_iff.mp ((le n).trans inf_le_right)
  obtain ⟨_,h,z⟩ := (x.and hn).exists
  exact h z

theorem recovery_of_ultrafilter [q.NeBot] {v : I → ℝ} (mono : Monotone tier)
    (h : ∀ U : UFrame I, U.f ≤ q → U.CI ∧
      ∃ d, L.Sampled r a tier U.f d ∧ Tendsto v U.f (𝓝 d)) :
    L.Recovery r a tier q v := by
  intro c hc ε hε
  apply pin_budget
  · rintro n m le i ⟨xs,x⟩
    exact ⟨xs,x.weaken mono hc le le_rfl⟩
  intro U le
  obtain ⟨inst,d,t,s⟩ := h U le
  obtain ⟨n,x⟩ := t.recovery mono c hc _ (half_pos hε)
  refine ⟨n,?_⟩
  have b := s.eventually (ge_mem_nhds (show d < d + ε/2 by linarith))
  filter_upwards [b,x] with i e ⟨xs,x⟩
  exact ⟨_,x.weaken mono hc le_rfl (by linarith)⟩

theorem sampled_of_ultrafilter [q.NeBot] (mono : Monotone tier)
    (h : ∀ U : UFrame I, U.f ≤ q → U.CI ∧ L.Sampled r a tier U.f v) :
    L.Sampled r a tier q v :=
  Recovery.sampled (recovery_of_ultrafilter mono fun U le =>
    ⟨(h U le).1,_,(h U le).2,tendsto_const_nhds⟩)


/-! ### Window qualifier check -/

lemma horizon {B : Type*} [Fintype B] [Nonempty B]
    {w : I → ℝ} {c : ℝ} (hc : 0 < c) (hw : ∀ i, c ≤ w i)
    (N d : B → I → ℝ)
    (pos : ∀ b, ∀ᶠ i in q, 0 < N b i ∧ 0 < d b i)
    (lim : ∀ b, Tendsto (fun i => N b i * (w i / d b i)) q (𝓝 0)) :
    ∃ W : I → ℝ, w ≤ W ∧ Tendsto W q atTop ∧
      ∀ b, Tendsto (fun i => N b i * (W i / d b i)) q (𝓝 0) := by
  let r b i := N b i * (w i / d b i)
  let x i := ∑ b, r b i
  have rx : ∀ᶠ i in q, ∀ b, 0 < r b i := by
    refine eventually_all.mpr fun b => (pos b).mono ?_
    exact fun i hi => mul_pos hi.1 (div_pos (hc.trans_le (hw i)) hi.2)
  have sm : Tendsto x q (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun b _ => lim b
  let y i := √(x i)
  have h : Tendsto y q (𝓝 0) := by simpa using sm.sqrt
  have larger : Tendsto (fun i => (y i)⁻¹) q atTop :=
    (tendsto_nhdsWithin_iff.mpr ⟨h,rx.mono fun i hi =>
      Real.sqrt_pos.mpr (Finset.sum_pos (fun b _ => hi b) Finset.univ_nonempty)⟩).inv_tendsto_nhdsGT_zero
  have hy i : 0 ≤ (y i)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have wp i := (hc.trans_le (hw i)).le
  refine ⟨fun i => w i + w i * (y i)⁻¹, fun i =>
    le_add_of_nonneg_right (mul_nonneg (wp i) (hy i)), ?_, fun b => ?_⟩
  · exact tendsto_atTop_mono
      (fun i => le_add_of_nonneg_of_le (wp i) (by gcongr; exact hw i))
      (larger.const_mul_atTop hc)
  · have h' : Tendsto (fun i => r b i * (y i)⁻¹) q (𝓝 0) := by
      refine squeeze_zero' (rx.mono fun i hi => mul_nonneg (hi b).le (hy i)) ?_ h
      filter_upwards [rx] with i hi
      calc
        _ ≤ x i * (y i)⁻¹ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ => (hi j).le) (Finset.mem_univ b)) (hy i)
        _ = y i := by rw [← div_eq_mul_inv]; exact Real.div_sqrt
    have z := (lim b).add h'
    rw [add_zero] at z
    exact z.congr fun i => by dsimp [r]; ring

/-- Through any positive horizon schedule bounded away from zero.
The requirement to also exhibit a horizon tending to infinity thus
imposes no additional constraint. -/
lemma FlatDuration.widen {s} (f : FlatDuration r a q s) (hne : a.Nonempty)
    (L : Lab S p) {c : ℝ} (hc : 0 < c) (hw : ∀ i, c ≤ s.W i) :
    ∃ W, s.W ≤ W ∧ L.Allowed r a q ⟨W,s.T⟩ := by
  have : Nonempty (↥a) := hne.to_subtype
  obtain ⟨W,b,g,z⟩ := horizon hc hw
    (fun b : a => fun i => Fintype.card (r.micro i b).Leaf)
    (fun b i => s.T i / (r.micro i b).M ^ 2)
    (fun b => f.pos.mono fun i hi => ⟨by positivity, div_pos hi (by positivity)⟩) f.ratio
  exact ⟨W,b,fun i => (hc.trans_le (hw i)).trans_le (b i),g,.inr ⟨f.pos,z⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Lab
