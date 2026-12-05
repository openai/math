module

public import OAI.Yamabe.Sobolev.MixedDef
public import OAI.Yamabe.Sobolev.Domain
import OAI.Yamabe.Sobolev.MixedCore
import OAI.Yamabe.Manifolds.Space.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace OAI

/-!
Algebra and locality of mixed Sobolev regularity.
-/

public section

open Yamabe.Manifolds
open Set Filter Topology

namespace Yamabe.Sobolev

variable {P Q Y Z : Type*} {X : Type}
  [TopologicalSpace P] [Space P]
  [TopologicalSpace Q] [Space Q]
  [TopologicalSpace X] [Space X] [Domain X]
  [TopologicalSpace Y] [Space Y]
  [TopologicalSpace Z] [Space Z]
variable {k : ℕ} {n n' : ℕ∞} {m : ℕ} [HighOrder m]
variable {f f' : P → X → Y} {p : P} {x : X} {s : Set P}

/-! ## Single-point criterion

Here `p ∈ s` is assumed separately, in contrast to the `insert p s`
convention for MixedRegularityWithin.
-/

open Yamabe.Manifolds.Space

omit [Space P] [Space X] [Domain X] in
private theorem par (x : X) (s : Set P) (p : P) :
    Tendsto Prod.fst (𝓝[s ×ˢ univ] (p, x)) (𝓝[s] p) :=
  tendsto_nhdsWithin_iff.mpr ⟨continuousWithinAt_fst,
    eventually_mem_nhdsWithin.mono fun _z hz => hz.1⟩

omit [Space P] [Space Q] [Space X] [Domain X] in
private theorem rpar {r : Q → P} {t : Set Q} {q : Q}
    (hr : ContinuousWithinAt r t q)
    (hm : ∀ᶠ q' in 𝓝[t] q, r q' ∈ s) (x : X) :
    Tendsto (fun z => (r z.1, z.2)) (𝓝[t ×ˢ univ] (q, x)) (𝓝[s ×ˢ univ] (r q, x)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(hr.tendsto.comp (par x t q)).prodMk_nhds
    continuousWithinAt_snd.tendsto,
    ((par x t q).eventually hm).mono fun _ h => ⟨h, trivial⟩⟩

omit [Space P] [Space X] [Domain X] in
private theorem hslice (x : X) (s : Set P) (p : P) :
    Tendsto (fun q => (q, x)) (𝓝[s] p) (𝓝[s ×ˢ univ] (p, x)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(continuousWithinAt_id.prodMk continuousWithinAt_const).tendsto,
    eventually_mem_nhdsWithin.mono fun _ h => ⟨h, trivial⟩⟩

omit [Space P] [Space X] [Domain X] in
private theorem vslice (x : X) (hp : p ∈ s) :
    Tendsto (fun y => (p, y)) (𝓝 x) (𝓝[s ×ˢ univ] (p, x)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_const.prodMk continuousAt_id).tendsto,
    .of_forall fun _ => ⟨hp, trivial⟩⟩

omit [Space P] [Space X] [Domain X] in
private theorem limit_mono {s' : Set P} (hs : s ∈ 𝓝[s'] p) (x : X) :
    𝓝[s' ×ˢ univ] (p, x) ≤ 𝓝[s ×ˢ univ] (p, x) :=
  nhdsWithin_le_of_mem
    (mem_of_superset ((par x s' p) hs) (fun _ h => ⟨h, trivial⟩))

private theorem fitFactor {v : P → Z} {g : P → Y} {h : Z → Y} {t : Set Z}
    (hv : Fits n v s p)
    (hh : Fits n h t (v p))
    (hf : ∀ᶠ q in 𝓝[s] p, v q ∈ t ∧ h (v q) = g q) (hp : p ∈ s) :
    Fits n g s p :=
  (hh.comp hv (hf.mono fun _ h => h.1) hp).congr_of_eventuallyEq
    (hf.mono fun _ h => h.2.symm) (hf.self_of_nhdsWithin hp).2.symm

omit [HighOrder m] in
private theorem MixedGerm.joint (hf : MixedGerm k m f s p x)
    (hp : p ∈ s) {r : ℕ} (hr : r ≤ k) (hm : r + 3 ≤ m) :
    Fits r (fun z => f z.1 z.2) (s ×ˢ univ) (p, x) := by
  obtain ⟨hh, hg, hF, he⟩ := hf
  exact fitFactor
    (((hh.of_le (by exact_mod_cast hr)).comp (f := Prod.fst) (x := (p, x)) (s := s ×ˢ univ) fits_fst
      (eventually_mem_nhdsWithin.mono fun _ h => h.1) ⟨hp, trivial⟩).prodMk (hg.joint hp hr hm))
    (hF.of_le (by exact_mod_cast show r ≤ k + m by omega))
    he ⟨hp, trivial⟩

private theorem MixedGerm.left (hf : MixedGerm k m f s p x)
    (hp : p ∈ s) : Fits k (fun q => f q x) s p := by
  obtain ⟨hh, hg, hF, he⟩ := hf
  exact fitFactor (hh.prodMk (hg.left hp)) (hF.of_le (le_self_add))
    ((hslice ..).eventually he) hp

omit [HighOrder m] in
private theorem MixedGerm.right (hf : MixedGerm k m f s p x)
    (hp : p ∈ s) {r : ℕ} (hm : r + 3 ≤ m) :
    Fits r (f p) univ x := by
  obtain @⟨_, _, _, _, _, _, _, h, _, _, _, hh, hg, hF, he⟩ := hf
  exact fitFactor ((fits_const (y := h p)).prodMk (hg.right hp hm))
    (hF.of_le (by exact_mod_cast show r ≤ k + m by omega))
    (((vslice x hp).eventually he).filter_mono nhdsWithin_le_nhds) trivial

namespace MixedGerm

theorem continuous (hf : MixedGerm k m f s p x) (hp : p ∈ s) :
    ContinuousWithinAt (fun z : P × X => f z.1 z.2) (s ×ˢ univ) (p, x) :=
  (hf.joint hp (Nat.zero_le _) (le_trans (by decide) (high_order m))).continuous

omit [HighOrder m] [Domain X] in
theorem mono_of_mem_nhdsWithin (hf : MixedGerm k m f s p x)
    {s' : Set P} (_hp : p ∈ s') (hs : s ∈ 𝓝[s'] p) : MixedGerm k m f s' p x := by
  obtain ⟨hh, hg, hF, he⟩ := hf
  exact .mk (hh.mono_of_mem_nhdsWithin hs) (hg.mono hs) hF (he.filter_mono (limit_mono hs x))

omit [Domain X] [HighOrder m] in
theorem of_le (hf : MixedGerm k m f s p x) (hp : p ∈ s)
    {k' m' : ℕ} [HighOrder m'] (hk : k' ≤ k) (hm : m' ≤ m) :
    MixedGerm k' m' f s p x := by
  obtain ⟨hh, hg, hF, he⟩ := hf
  exact .mk (hh.of_le (by exact_mod_cast hk)) (hg.of_le hp hk hm)
    (hF.of_le (add_le_add (by exact_mod_cast hk) (by exact_mod_cast hm))) he

omit [Domain X] [HighOrder m] in
theorem congr (hf : MixedGerm k m f s p x) (_hp : p ∈ s)
    (he : ∀ᶠ z in 𝓝[s ×ˢ univ] (p, x), f' z.1 z.2 = f z.1 z.2) :
    MixedGerm k m f' s p x := by
  obtain ⟨hh, hg, hF, hF'⟩ := hf
  exact .mk hh hg hF ((hF'.and he).mono fun _ h => ⟨h.1.1, h.1.2.trans h.2.symm⟩)

omit [HighOrder m] [Domain X] in
theorem reparam {r : Q → P} {t : Set Q} {q : Q}
    (hf : MixedGerm k m f s (r q) x) (hr : Space.Fits k r t q) (hq : q ∈ t)
    (hm : ∀ᶠ q' in 𝓝[t] q, r q' ∈ s) :
    MixedGerm k m (fun q' => f (r q')) t q x := by
  obtain @⟨_, _, _, _, _, _, _, _, g, _, _, hh, hg, hF, he⟩ := hf
  exact .mk (g := fun q => g (r q)) (hh.comp hr hm hq) (hg.reparam hr hq hm) hF
    ((rpar hr.continuous hm x).eventually he)

omit [Domain X] [HighOrder m] in
theorem post {g : Y → Z} {t : Set Y}
    (hf : MixedGerm k m f s p x) (hp : p ∈ s)
    (hg : Space.Fits (k + m) g t (f p x))
    (hm : ∀ᶠ z in 𝓝[s ×ˢ univ] (p, x), f z.1 z.2 ∈ t) :
    MixedGerm k m (fun p x => g (f p x)) s p x := by
  obtain @⟨B, _, _, E, _, _, _, h, u, v, F, hh, hu, hF, he⟩ := hf
  have hv : (h p, u p x) ∈ v ∧ F (h p, u p x) = f p x :=
    he.self_of_nhdsWithin ⟨hp, trivial⟩
  rw [← hv.2] at hg
  refine .mk (t := v ∩ F ⁻¹' t) hh hu
    (hg.comp (hF.mono inter_subset_left)
      (eventually_mem_nhdsWithin.mono fun _ h => h.2)
      ⟨hv.1, show F _ ∈ t by rw [hv.2]; exact hm.self_of_nhdsWithin ⟨hp, trivial⟩⟩) ?_
  filter_upwards [he, hm] with z hz hzt
  exact ⟨⟨hz.1, show F _ ∈ t by rw [hz.2]; exact hzt⟩, congrArg g hz.2⟩

omit [Domain X] in
theorem prodMk {g : P → X → Z} (hf : MixedGerm k m f s p x)
    (hg : MixedGerm k m g s p x) (hp : p ∈ s) :
    MixedGerm k m (fun p x => (f p x, g p x)) s p x := by
  obtain @⟨B, _, _, E, _, _, _, h, u, v, F, hh, hu, hF, he⟩ := hf
  obtain @⟨B', _, _, E', _, _, _, h', u', v', F', hh', hu', hF', he'⟩ := hg
  let l := fun z : (B × B') × (E × E') => (z.1.1, z.2.1)
  let r := fun z : (B × B') × (E × E') => (z.1.2, z.2.2)
  let t := l ⁻¹' v ∩ r ⁻¹' v'
  let a := ((h p, h' p), (u p x, u' p x))
  have ha : a ∈ t := ⟨(he.self_of_nhdsWithin ⟨hp, trivial⟩).1,
      (he'.self_of_nhdsWithin ⟨hp, trivial⟩).1⟩
  have hl : Fits (k + m) l t a := (smoothWithin_fst.fst.prodMk smoothWithin_snd.fst).fits
  have hr : Fits (k + m) r t a := (smoothWithin_fst.snd.prodMk smoothWithin_snd.snd).fits
  refine .mk (g := fun p x => (u p x, u' p x)) (hh.prodMk hh') (hu.prodMk hu' hp)
    ((hF.comp (f := l) (x := a) hl (eventually_mem_nhdsWithin.mono fun _ h => h.1) ha).prodMk
      (hF'.comp (f := r) (x := a) hr (eventually_mem_nhdsWithin.mono fun _ h => h.2) ha)) ?_
  filter_upwards [he, he'] with z hz hz'
  exact ⟨⟨hz.1, hz'.1⟩, Prod.ext hz.2 hz'.2⟩

omit [Domain X] in
theorem iff_localProfiles {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : P → X → E} (hp : p ∈ s) :
    MixedGerm k m g s p x ↔ LocalProfiles k m g s p x := by
  constructor
  · rintro @⟨_, _, _, _, _, _, _, h, u, _, F, hh, hu, hF, he⟩
    have hu' : LocalProfiles k m (fun p x => F (h p, u p x)) s p x :=
      hu.postW hp hh hF (he.mono fun _ h => h.1)
    intro _ hd
    exact hu'.congr (he.mono fun _ h => h.2.symm) hd
  intro hg
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have hh : Fits k (fun _ => (0 : ℝ)) s p := fits_const
  have he : Smooth (k + m) (fun z : ℝ × E => e z.2) :=
    (Smooth.of_contDiff e.contDiff).comp smooth_snd
  refine .mk (g := fun p x => e (g p x)) hh (hg.postW hp hh he.fits (.of_forall fun _ => trivial))
    ((Smooth.of_contDiff e.symm.contDiff).comp smooth_snd).fits ?_
  exact .of_forall fun _ => ⟨trivial, e.symm_apply_apply _⟩

end MixedGerm

/-! ## Mixed plots -/

namespace MixedRegularityWithin

omit [Domain X] [HighOrder m] in
theorem test_iff (hp : p ∈ s) : MixedRegularityWithin n m f s p x ↔
    ∀ᶠ z in 𝓝[s ×ˢ univ] (p, x), ∀ k : ℕ, k ≤ n → MixedGerm k m f s z.1 z.2 := by
  constructor
  · intro h; simpa only [insert_eq_of_mem hp] using h.test
  · intro h; exact ⟨by simpa only [insert_eq_of_mem hp]⟩

omit [Domain X] [HighOrder m] in
theorem core (hf : MixedRegularityWithin n m f s p x) (hp : p ∈ s) (hk : k ≤ n) :
    MixedGerm k m f s p x :=
  ((test_iff hp).mp hf).self_of_nhdsWithin ⟨hp, trivial⟩ k hk

omit [HighOrder m] [Domain X] in
theorem mono_of_mem_nhdsWithin (hf : MixedRegularityWithin n m f s p x)
    {s' : Set P} (hs : s ∈ 𝓝[s'] p) : MixedRegularityWithin n m f s' p x := by
  have he := insert_mem_nhdsWithin_insert hs
  constructor
  filter_upwards [hf.test.filter_mono (limit_mono he x),
    (par x (insert p s') p).eventually
      (eventually_eventually_nhdsWithin.mpr (eventually_mem_set.mpr he)),
    eventually_mem_nhdsWithin]
    with z hz hz' hz'' k hk using (hz k hk).mono_of_mem_nhdsWithin hz''.1 hz'

omit [HighOrder m] [Domain X] in
theorem mono (hf : MixedRegularityWithin n m f s p x) {s' : Set P} (hs : s' ⊆ s) :
    MixedRegularityWithin n m f s' p x :=
  hf.mono_of_mem_nhdsWithin (mem_of_superset self_mem_nhdsWithin hs)

omit [Domain X] [HighOrder m] in
theorem insert_self (hf : MixedRegularityWithin n m f s p x) : MixedRegularityWithin n m f
    (insert p s) p x :=
  (test_iff (mem_insert ..)).mpr hf.test

omit [Domain X] [HighOrder m] in
theorem of_le (hf : MixedRegularityWithin n m f s p x) (hn : n' ≤ n) :
    MixedRegularityWithin n' m f s p x :=
  ⟨hf.test.mono fun _ h k hk => h k (hk.trans hn)⟩

omit [Domain X] [HighOrder m] in
theorem lower (hf : MixedRegularityWithin n m f s p x) {m' : ℕ} [HighOrder m'] (hm : m' ≤ m) :
    MixedRegularityWithin n m' f s p x := by
  constructor
  filter_upwards [hf.test, eventually_mem_nhdsWithin] with z hz hz' k hk
  exact (hz k hk).of_le hz'.1 le_rfl hm

omit [Domain X] [HighOrder m] in
theorem congr (hf : MixedRegularityWithin n m f s p x)
    (he : ∀ᶠ z in 𝓝[insert p s ×ˢ univ] (p, x), f' z.1 z.2 = f z.1 z.2) :
    MixedRegularityWithin n m f' s p x := by
  constructor
  filter_upwards [hf.test, eventually_eventually_nhdsWithin.mpr he, eventually_mem_nhdsWithin]
    with z hz he hz' k hk using (hz k hk).congr hz'.1 he

omit [HighOrder m] [Domain X] in
theorem eventually (hf : MixedRegularityWithin n m f s p x) :
    ∀ᶠ z in 𝓝[insert p s ×ˢ univ] (p, x), MixedRegularityWithin n m f s z.1 z.2 := by
  filter_upwards [eventually_eventually_nhdsWithin.mpr hf.test, eventually_mem_nhdsWithin]
    with z hz hz'
  exact ((test_iff hz'.1).mpr hz).mono (subset_insert ..)

omit [Domain X] [HighOrder m] in
theorem of_eventually_finite
    (h : ∀ᶠ z in 𝓝[insert p s ×ˢ univ] (p, x),
      ∀ k : ℕ, k ≤ n → MixedRegularityWithin k m f (insert p s) z.1 z.2) :
    MixedRegularityWithin n m f s p x := by
  constructor
  filter_upwards [h, eventually_mem_nhdsWithin] with z hz hz' k hk
  exact (hz k hk).core hz'.1 le_rfl

theorem continuousWithinAt (hf : MixedRegularityWithin n m f s p x) :
    ContinuousWithinAt (fun z : P × X => f z.1 z.2) (s ×ˢ univ) (p, x) := by
  have hp : p ∈ insert p s := mem_insert ..
  exact ((hf.insert_self.core hp (k := 0) (by simp)).continuous hp).mono
    (prod_mono (subset_insert ..) (Subset.refl _))

omit [HighOrder m] [Domain X] in
theorem reparamW {r : Q → P} {t : Set Q} {q : Q}
    (hf : MixedRegularityWithin n m f s (r q) x) (hr : SmoothWithin n r t q)
    (hm : ∀ᶠ q' in 𝓝[t] q, r q' ∈ s) :
    MixedRegularityWithin n m (fun q' => f (r q')) t q x := by
  have hm' : ∀ᶠ q' in 𝓝[insert q t] q, r q' ∈ insert (r q) s :=
    mem_nhdsWithin_insert.mpr ⟨mem_insert .., hm.mono fun _ => mem_insert_of_mem _⟩
  constructor
  filter_upwards [(rpar hr.insert_self.continuousWithinAt hm' x).eventually hf.test,
    (par x _ q).eventually hr.test,
    (par x _ q).eventually (eventually_eventually_nhdsWithin.mpr hm'), eventually_mem_nhdsWithin]
    with z hz hr hm hz' k hk using (hz k hk).reparam (hr.of_le hk) hz'.1 hm

theorem postW {g : Y → Z} {t : Set Y}
    (hf : MixedRegularityWithin n m f s p x)
    (hg : SmoothWithin (n + m) g t (f p x))
    (hm : ∀ᶠ z in 𝓝[insert p s ×ˢ univ] (p, x), f z.1 z.2 ∈ t) :
    MixedRegularityWithin n m (fun p x => g (f p x)) s p x := by
  have ht := tendsto_nhdsWithin_iff.mpr ⟨hf.insert_self.continuousWithinAt.tendsto, hm⟩
  constructor
  filter_upwards [hf.test, ht.eventually hg.eventually, eventually_eventually_nhdsWithin.mpr hm,
    eventually_mem_nhdsWithin] with z hz hg hm hz' k hk
  exact (hz k hk).post hz'.1 (hg.fits.of_le (add_le_add_left hk _)) hm

theorem post {g : Y → Z} (hf : MixedRegularityWithin n m f s p x)
    (hg : SmoothAt (n + m) g (f p x)) :
    MixedRegularityWithin n m (fun p x => g (f p x)) s p x :=
  hf.postW hg (.of_forall fun _ => trivial)

omit [Domain X] in
theorem prodMk {g : P → X → Z} (hf : MixedRegularityWithin n m f s p x)
    (hg : MixedRegularityWithin n m g s p x) :
    MixedRegularityWithin n m (fun p x => (f p x, g p x)) s p x := by
  constructor
  filter_upwards [hf.test, hg.test, eventually_mem_nhdsWithin] with z hf hg hz k hk
  exact (hf k hk).prodMk (hg k hk) hz.1

theorem fst {g : P → X → Y × Z} (hg : MixedRegularityWithin n m g s p x) :
    MixedRegularityWithin n m (fun p x => (g p x).1) s p x :=
  hg.post smoothAt_fst

theorem snd {g : P → X → Y × Z} (hg : MixedRegularityWithin n m g s p x) :
    MixedRegularityWithin n m (fun p x => (g p x).2) s p x :=
  hg.post smoothAt_snd

theorem apply {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, Space (E i)] {g : P → X → ∀ i, E i}
    (hg : MixedRegularityWithin n m g s p x) (i : ι) :
    MixedRegularityWithin n m (fun p x => g p x i) s p x :=
  hg.post (smooth_apply i).smoothAt

omit [HighOrder m] [Domain X] in
theorem param {A : Type} [TopologicalSpace A] [Space A] {h : P → A}
    (hh : SmoothWithin n h s p) :
    MixedRegularityWithin n m (fun p (_ : X) => h p) s p x := by
  constructor
  filter_upwards [(par x _ p).eventually hh.test] with z hz k hk
  exact .mk (g := fun _ _ => (0 : ℝ)) (hz.of_le hk) (LocalProfiles.zero (E := ℝ))
    (fits_fst (u := univ)) (.of_forall fun _ => ⟨trivial, rfl⟩)

theorem const {y : Y} :
    MixedRegularityWithin n m (fun (_ : P) (_ : X) => y) s p x :=
  (param (smoothWithin_const (y := (0 : ℝ)))).post (smoothAt_const (y := y))

theorem pi {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] [∀ i, Space (E i)] {g : P → X → ∀ i, E i}
    (hg : ∀ i, MixedRegularityWithin n m (fun p x => g p x i) s p x) :
    MixedRegularityWithin n m g s p x := by
  classical
  -- Assemble one component at a time to keep auxiliary spaces small.
  suffices ∀ t : Finset ι, ∃ u : P → X → (∀ i, E i), MixedRegularityWithin n m u s p x ∧
      ∀ q y i, i ∈ t → u q y i = g q y i by
    obtain ⟨u, hu, he⟩ := this Finset.univ
    exact hu.congr (.of_forall fun _ => (funext (fun i => he _ _ i (Finset.mem_univ i))).symm)
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ _ => g p x, const, by simp⟩
  | @insert i t hi ih =>
    obtain ⟨u, hu, he⟩ := ih
    have h : Smooth (n + m) (fun z : (∀ j, E j) × E i => Function.update z.1 i z.2) := by
      intro z
      apply SmoothAt.pi
      intro j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self]
        exact smoothAt_snd
      · simp only [Function.update_of_ne hj]
        exact smoothAt_fst.apply j
    refine ⟨_, (hu.prodMk (hg i)).post h.smoothAt, ?_⟩
    intro q y j hj
    by_cases hji : j = i
    · subst j; exact Function.update_self ..
    · exact (Function.update_of_ne hji _ _).trans
        (he q y j ((Finset.mem_insert.mp hj).resolve_left hji))

omit [HighOrder m] in
theorem joint (hf : MixedRegularityWithin n m f s p x)
    {r : ℕ} (hr : r ≤ n) (hm : r + 3 ≤ m) :
    SmoothWithin r (fun z : P × X => f z.1 z.2) (s ×ˢ univ) (p, x) := by
  refine SmoothWithin.mono ?_ (prod_mono (subset_insert p _) (Subset.refl _))
  rw [smoothWithin_iff_of_mem (x := (p, x)) (s := insert p s ×ˢ univ) ⟨mem_insert .., trivial⟩]
  filter_upwards [hf.test, eventually_mem_nhdsWithin] with z hz hz'
  exact (hz r hr).joint hz'.1 le_rfl hm

theorem left (hf : MixedRegularityWithin n m f s p x) :
    SmoothWithin n (fun p' => f p' x) s p := by
  constructor
  filter_upwards [(hslice ..).eventually hf.test, eventually_mem_nhdsWithin] with q hq hq'
  exact fits_iff_forall_nat.mpr fun k hk => (hq k hk).left hq'

omit [HighOrder m] in
theorem right (hf : MixedRegularityWithin n m f s p x)
    {r : ℕ} (hm : r + 3 ≤ m) :
    SmoothAt r (f p) x := by
  have hp : p ∈ insert p s := mem_insert ..
  exact smoothAt_iff.mpr (((vslice x hp).eventually hf.test).mono fun _ h =>
    (h 0 (by simp)).right hp hm)

omit [Domain X] in
theorem of_joint_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : P → X → E}
    (hg : SmoothWithin (n + m) (fun z => g z.1 z.2) (insert p s ×ˢ univ) (p, x)) :
    MixedRegularityWithin n m g s p x := by
  constructor
  filter_upwards [hg.eventually, eventually_mem_nhdsWithin] with z hg hz k hk
  exact (MixedGerm.iff_localProfiles hz.1).mpr (LocalProfiles.of_joint hz.1 (hg.fits.of_le (add_le_add_left hk _)))

theorem space_id : MixedRegularityWithin n m (fun (_ : P) (x : X) => x) s p x := by
  obtain ⟨d, _, t, ht, b, u, _, _, hu, he, _⟩ := LocalProfiles.exists_good x
  have ht' : MixedRegularityWithin n m (fun (_ : P) x => t x) s p x :=
    of_joint_normed ((ht.of_le le_top).comp_smoothWithin smoothWithin_snd)
  have hm := (continuousWithinAt_snd (s := insert p s ×ˢ univ) (p := (p, x))).tendsto.eventually he
  exact (ht'.postW (hu.of_le le_top) (hm.mono fun _ h => h.1)).congr
    (hm.mono fun _ h => h.2.symm)

theorem space {g : X → Y} (hg : SmoothAt (n + m) g x) :
    MixedRegularityWithin n m (fun (_ : P) x => g x) s p x :=
  space_id.post hg

theorem of_joint {A : Type} [TopologicalSpace A] [Space A]
    {g : A → X → Y} {q : A} {t : Set A}
    (hg : SmoothWithin (n + m) (fun z => g z.1 z.2) (insert q t ×ˢ univ) (q, x)) :
    MixedRegularityWithin n m g t q x :=
  ((param smoothWithin_id).prodMk space_id).postW hg eventually_mem_nhdsWithin

omit [Domain X] in
theorem slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : P → X → E} {t : Set Q} {q : Q}
    (hg : MixedRegularityWithin n m g s p x) :
    MixedRegularityWithin n' m (fun _ => g p) t q x := by
  have hp : p ∈ insert p s := mem_insert ..
  constructor
  filter_upwards [continuousWithinAt_snd.tendsto.eventually ((vslice x hp).eventually hg.test),
    eventually_mem_nhdsWithin] with z hz hz' k hk
  exact (MixedGerm.iff_localProfiles hz'.1).mpr
    (LocalProfiles.freeze (f := g) ((MixedGerm.iff_localProfiles hp).mp (hz 0 (by simp))) hp)

end MixedRegularityWithin

namespace MixedRegularity

omit [HighOrder m] [Domain X] in
theorem mixedRegularityWithin (hf : MixedRegularity n m f p x) :
    MixedRegularityWithin n m f s p x :=
  hf.mono (subset_univ _)

theorem continuousAt (hf : MixedRegularity n m f p x) :
    ContinuousAt (fun z : P × X => f z.1 z.2) (p, x) := by
  simpa only [univ_prod_univ, continuousWithinAt_univ] using MixedRegularityWithin.continuousWithinAt hf

omit [HighOrder m] [Domain X] in
theorem eventually (hf : MixedRegularity n m f p x) :
    ∀ᶠ z in 𝓝 (p, x), MixedRegularity n m f z.1 z.2 := by
  simpa only [insert_eq_of_mem (mem_univ _), univ_prod_univ, nhdsWithin_univ] using
    MixedRegularityWithin.eventually hf

omit [Domain X] [HighOrder m] in
theorem congr (hf : MixedRegularity n m f p x)
    (he : ∀ᶠ z in 𝓝 (p, x), f' z.1 z.2 = f z.1 z.2) :
    MixedRegularity n m f' p x :=
  MixedRegularityWithin.congr hf (he.filter_mono nhdsWithin_le_nhds)

omit [HighOrder m] [Domain X] in
theorem reparam {r : Q → P} {q : Q}
    (hf : MixedRegularity n m f (r q) x) (hr : SmoothAt n r q) :
    MixedRegularity n m (fun q' => f (r q')) q x :=
  MixedRegularityWithin.reparamW hf hr (.of_forall fun _ => trivial)

omit [HighOrder m] [Domain X] in
theorem param {A : Type} [TopologicalSpace A] [Space A] {h : P → A}
    (hh : SmoothAt n h p) :
    MixedRegularity n m (fun p (_ : X) => h p) p x :=
  MixedRegularityWithin.param hh

omit [HighOrder m] in
theorem joint (hf : MixedRegularity n m f p x)
    {r : ℕ} (hr : r ≤ n) (hm : r + 3 ≤ m) :
    SmoothAt r (fun z : P × X => f z.1 z.2) (p, x) := by
  simpa only [univ_prod_univ, smoothWithin_univ] using MixedRegularityWithin.joint hf hr hm

theorem left (hf : MixedRegularity n m f p x) :
    SmoothAt n (fun p' => f p' x) p :=
  MixedRegularityWithin.left hf

theorem of_joint {A : Type} [TopologicalSpace A] [Space A]
    {g : A → X → Y} {q : A}
    (hg : SmoothAt (n + m) (fun z => g z.1 z.2) (q, x)) :
    MixedRegularity n m g q x :=
  MixedRegularityWithin.of_joint hg.smoothWithin

end MixedRegularity

end Yamabe.Sobolev

namespace Yamabe.Sobolev.MixedRegularityWithin
attribute [jet] prodMk fst snd space_id
attribute [jet low] param const space
attribute [jet_split f g] post
end Yamabe.Sobolev.MixedRegularityWithin

end

end OAI
