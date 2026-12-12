module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Zariski equisingularity via Lipschitz matching

Interpolation across a finite set in ℂ whose displacements have small
Lipschitz constant. We give the tool in a form useful when the input
varies up to permutation, via proper quotient maps.

Also relative-error bookkeeping and tools for continuous homeomorphisms
varying in families.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Equisingularity

open Set Filter Topology

/-- Relative error, allowing vanishing. -/
def Rel (ε : ℝ) (x y : ℂ) : Prop :=
  ‖y - x‖ ≤ ε * ‖x‖

namespace Rel

variable {ε δ : ℝ} {x y : ℂ}

lemma refl (hε : 0 ≤ ε) (x : ℂ) : Rel ε x x := by
  simp [Rel, mul_nonneg hε]

lemma zero (ε : ℝ) : Rel ε 0 0 := by simp [Rel]

lemma mono (h : Rel ε x y) (le : ε ≤ δ) : Rel δ x y :=
  le_trans h (mul_le_mul_of_nonneg_right le (norm_nonneg _))

lemma zero_iff (h : Rel ε x y) (hε : ε < 1) : x = 0 ↔ y = 0 := by
  constructor
  · rintro rfl; simpa [Rel] using h
  · rintro rfl
    rw [Rel, zero_sub, norm_neg] at h
    by_contra hx
    exact h.not_gt (by simpa using mul_lt_mul_of_pos_right hε (norm_pos_iff.mpr hx))

lemma mul_right (h : Rel ε x y) (z : ℂ) : Rel ε (x*z) (y*z) := by
  rw [Rel, ← sub_mul, norm_mul, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

lemma factor (h : Rel ε x y) (hε : 0 ≤ ε) : ∃ z : ℂ, dist z 1 ≤ ε ∧ y = z*x := by
  by_cases hx : x = 0
  · subst x
    exact ⟨1, by simpa, by simpa [Rel] using h⟩
  refine ⟨y/x, ?_, (div_mul_cancel₀ _ hx).symm⟩
  rwa [dist_eq_norm, div_sub_one hx, norm_div, div_le_iff₀ (norm_pos_iff.mpr hx)]

lemma prod_control (ι : Type) [Fintype ι] (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f g : ι → ℂ, (∀ i, Rel δ (f i) (g i)) →
      Rel ε (∏ i, f i) (∏ i, g i) := by
  obtain ⟨δ, hδ, key⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (fun z : ι → ℂ => ∏ i, z i) 1 by fun_prop) ε hε
  refine ⟨δ/2, by positivity, fun f g h => ?_⟩
  choose z hz r using fun i => (h i).factor (by positivity)
  have e := key (x := z) (lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).mpr hz)
    (half_lt_self hδ))
  simp only [Pi.one_apply, Finset.prod_const_one, dist_eq_norm] at e
  simp_rw [r, Finset.prod_mul_distrib]
  simpa using (show Rel ε 1 (∏ i, z i) by simpa [Rel] using e.le).mul_right (∏ i, f i)

end Rel

/-- A matching of two finite tuples: differences have small relative error,
i.e. displacement has small Lipschitz constant on the source. -/
def Matches {ι : Type} (ε : ℝ) (a b : ι → ℂ) : Prop :=
  ∀ i j, Rel ε (a i - a j) (b i - b j)

namespace Matches

variable {ι : Type} {ε : ℝ} {a b : ι → ℂ}

lemma refl (h : 0 ≤ ε) (a : ι → ℂ) : Matches ε a a :=
  fun _ _ => Rel.refl h _

lemma displacement (h : Matches ε a b) (i j : ι) :
    ‖(b i - a i) - (b j - a j)‖ ≤ ε * dist (a i) (a j) := by
  rw [sub_sub_sub_comm, dist_eq_norm]
  exact h i j

lemma stretch (h : Matches ε a b) (he : ε ≤ 1/2) (i j : ι) :
    dist (a i) (a j) ≤ 2 * dist (b i) (b j) := by
  have h' := (h i j).mono he
  rw [Rel, norm_sub_rev] at h'
  simp only [dist_eq_norm]
  linarith [norm_sub_norm_le (a i - a j) (b i - b j)]

variable [Fintype ι]

/-- If two matchings differ only by permuting their targets they agree,
provided ε is sufficiently small. -/
lemma unique (he : 0 ≤ ε) (he' : ε ≤ 1/2) (tiny : 4 * ε * Nat.card (Equiv.Perm ι) < 1)
    (σ : Equiv.Perm ι) (h : Matches ε a b) (h' : Matches ε a (b ∘ σ)) :
    b ∘ σ = b := by
  let N := Nat.card (Equiv.Perm ι)
  let d (i : ι) := b (σ i) - b i
  have step (j : ι) : dist (d j) (d (σ j)) ≤ 4 * ε * ‖d j‖ := by
    have d1 := h (σ j) j
    have d2 := h' (σ j) j
    unfold Rel at d1 d2
    refine (dist_triangle _ (a (σ j) - a j) _).trans ?_
    rw [dist_comm _ (d (σ j)), dist_eq_norm, dist_eq_norm]
    refine (add_le_add d1 d2).trans ?_
    have e := mul_le_mul_of_nonneg_left (h.stretch he' (σ j) j) he
    rw [dist_eq_norm, dist_eq_norm] at e
    unfold d
    linarith
  funext i
  by_contra hdi
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun j => ‖d j‖) ⟨i, Finset.mem_univ _⟩
  have pos : 0 < ‖d k‖ := (norm_pos_iff.mpr (sub_ne_zero.mpr hdi)).trans_le (hk _ (Finset.mem_univ i))
  let f (n : ℕ) := (σ ^ n) k
  have suc (n : ℕ) : f (n+1) = σ (f n) := by simp [f, pow_succ']
  have small (n : ℕ) (hn : n ∈ Finset.range N) : ‖d k - d (f n)‖ < ‖d k‖ := by
    have bd := dist_le_range_sum_dist (fun m => d (f m)) n
    rw [show f 0 = k by simp [f], dist_eq_norm] at bd
    refine bd.trans_lt ?_
    have w (m : ℕ) (_ : m ∈ Finset.range n) :
        dist (d (f m)) (d (f (m+1))) ≤ 4*ε*‖d k‖ := by
      rw [suc]
      exact (step _).trans (mul_le_mul_of_nonneg_left (hk _ (Finset.mem_univ _)) (by positivity))
    refine (Finset.sum_le_sum w).trans_lt ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, mul_comm (n : ℝ)]
    rw [mul_lt_iff_lt_one_left pos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.mem_range.mp hn).le)
      (by positivity)) tiny
  have eq : ∑ n ∈ Finset.range N, d (f n) = 0 := by
    have tel := Finset.sum_range_sub (fun n => b (f n)) N
    rw [show f N = f 0 by simp [f, N, pow_card_eq_one']] at tel
    simpa only [suc, sub_self] using tel
  have contra := (norm_sum_le (Finset.range N) (fun n => d k - d (f n))).trans_lt
    (Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.card_pos (α := Equiv.Perm ι)).ne') small)
  rw [Finset.sum_sub_distrib, eq, sub_zero, Finset.sum_const, Finset.sum_const] at contra
  simp only [nsmul_eq_mul, norm_mul, Complex.norm_natCast, lt_self_iff_false] at contra

end Matches

/-- A continuous family of homeomorphisms. -/
structure Motion (T X : Type) [TopologicalSpace T] [TopologicalSpace X] where
  e : T → X ≃ X
  forward : Continuous (fun p : T × X => e p.1 p.2)
  back : Continuous (fun p : T × X => (e p.1).symm p.2)

namespace Motion

variable {S T X Y : Type} [TopologicalSpace S] [TopologicalSpace T]
  [TopologicalSpace X] [TopologicalSpace Y]

def still (T X : Type) [TopologicalSpace T] [TopologicalSpace X] : Motion T X where
  e _ := Equiv.refl _
  forward := continuous_snd
  back := continuous_snd

variable (f : Motion T X)

@[fun_prop]
lemma cont {a : S → T} {b : S → X} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun s => f.e (a s) (b s)) :=
  f.forward.comp (ha.prodMk hb)

@[fun_prop]
lemma cont_symm {a : S → T} {b : S → X} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun s => (f.e (a s)).symm (b s)) :=
  f.back.comp (ha.prodMk hb)

def pull (a : S → T) (ha : Continuous a) : Motion S X where
  e s := f.e (a s)
  forward := by fun_prop
  back := by fun_prop

def thenDo (g : Motion T X) : Motion T X where
  e t := (f.e t).trans (g.e t)
  forward := g.cont continuous_fst f.forward
  back := f.cont_symm continuous_fst g.back

def chart (h : X ≃ₜ Y) : Motion T Y where
  e t := h.symm.toEquiv.trans ((f.e t).trans h.toEquiv)
  forward := h.continuous.comp (f.cont continuous_fst (h.symm.continuous.comp continuous_snd))
  back := h.continuous.comp (f.cont_symm continuous_fst (h.symm.continuous.comp continuous_snd))

def stack (g : Motion (T × X) Y) : Motion T (X × Y) where
  e t :=
    { toFun := fun p => (f.e t p.1, g.e (t,p.1) p.2)
      invFun := fun p => ((f.e t).symm p.1, (g.e (t,(f.e t).symm p.1)).symm p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  forward := by change Continuous (fun p : T × X × Y =>
      (f.e p.1 p.2.1, g.e (p.1,p.2.1) p.2.2)); fun_prop
  back := by
    change Continuous (fun p : T × X × Y =>
      ((f.e p.1).symm p.2.1, (g.e (p.1,(f.e p.1).symm p.2.1)).symm p.2.2))
    fun_prop

lemma of_shift (d : T → ℂ → ℂ) (cd : Continuous (Function.uncurry d))
    {K : ℝ} (hk : 0 ≤ K) (hk' : K < 1)
    (lip : ∀ t z w, ‖d t z - d t w‖ ≤ K * dist z w) :
    ∃ m : Motion T ℂ, ∀ t z, m.e t z = z + d t z := by
  let a (p : T × ℂ) (x : ℂ) := p.2 - d p.1 x
  have c (p) : ContractingWith ⟨K,hk⟩ (a p) := by
    refine ⟨hk', .of_dist_le_mul (fun z w => ?_)⟩
    unfold a
    rw [ dist_sub_left, dist_eq_norm]
    exact lip _ _ _
  let g (p) := (c p).fixedPoint _
  have h (p) : a p (g p) = g p := (c p).fixedPoint_isFixedPt
  have gc : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun p => tendsto_iff_dist_tendsto_zero.mpr ?_
    have cc : Continuous (fun q => dist (g p) (a q (g p)) / (1-K)) :=
      (continuous_const.dist (continuous_snd.sub
        (cd.comp (continuous_fst.prodMk continuous_const)))).div_const _
    have t := cc.continuousAt (x := p) |>.tendsto
    rw [h, dist_self, zero_div] at t
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun q => (dist_comm ..).le.trans ((c q).dist_fixedPoint_le _)) t
  let e (t : T) : ℂ ≃ ℂ :=
    { toFun := fun z => z + d t z
      invFun := fun z => g (t,z)
      left_inv := fun z => ((c (t, z + d t z)).fixedPoint_unique (add_sub_cancel_right ..)).symm
      right_inv := fun z => (sub_eq_iff_eq_add.mp (h (t,z))).symm }
  exact ⟨⟨e, continuous_snd.add cd, gc⟩, fun _ _ => rfl⟩

end Motion

namespace Extension
variable {ι : Type}

def lower (r : ℝ) (a : ι → ℂ) (d : ι → ℝ) (z : ℂ) : ℝ :=
  ⨆ i, d i - r * dist z (a i)

def extend (r : ℝ) (a : ι → ℂ) (d : ι → ℝ) (z : ℂ) : ℝ :=
  lower r a d z - lower r a 0 z

/-- A Lipschitz extension formula normalized to preserve zero. -/
def shift (r : ℝ) (a b : ι → ℂ) (z : ℂ) : ℂ :=
  ⟨extend r a (fun i => (b i - a i).re) z,
    extend r a (fun i => (b i - a i).im) z⟩

variable {r : ℝ} {a b : ι → ℂ}

lemma perm (σ : Equiv.Perm ι) (z : ℂ) :
    shift r (a ∘ σ) (b ∘ σ) z = shift r a b z := by
  have key (d : ι → ℝ) : lower r (a ∘ σ) (d ∘ σ) z = lower r a d z :=
    Equiv.iSup_comp (g := fun i => d i - r * dist z (a i)) σ
  have e (d : ι → ℝ) : extend r (a ∘ σ) (d ∘ σ) z = extend r a d z :=
    congrArg₂ (· - ·) (key d) (key 0)
  exact Complex.ext (e (fun i => (b i - a i).re)) (e (fun i => (b i - a i).im))

lemma self (z : ℂ) : shift r a a z = 0 := by
  simp [shift, extend, ← Pi.zero_def]
  rfl

variable [Fintype ι]

private lemma sup_lip : LipschitzWith 1 (fun f : ι → ℝ => ⨆ i, f i) := by
  apply LipschitzWith.of_dist_le_mul
  cases isEmpty_or_nonempty ι
  · intro f g; rw [Subsingleton.elim f g, dist_self, dist_self, mul_zero]
  have k (f g : ι → ℝ) : (⨆ i, f i) - (⨆ i, g i) ≤ dist f g := by
    refine sub_le_iff_le_add.mpr (ciSup_le fun i => ?_)
    refine (sub_le_iff_le_add.mp (?_ : f i - g i ≤ dist f g)).trans
      (add_le_add (le_refl _) (le_ciSup (finite_range g).bddAbove i))
    exact (le_abs_self _).trans (dist_le_pi_dist f g i)
  intro f g
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  exact abs_sub_le_iff.mpr ⟨k f g, (k g f).trans_eq (dist_comm ..)⟩

lemma continuous {T : Type} [TopologicalSpace T] {a b : T → ι → ℂ} {z : T → ℂ}
    (ca : Continuous a) (cb : Continuous b) (cz : Continuous z) :
    Continuous fun t => shift r (a t) (b t) (z t) := by
  have L (d : T → ι → ℝ) (c : Continuous d) :
      Continuous fun t => lower r (a t) (d t) (z t) :=
    sup_lip.continuous.comp (continuous_pi (by fun_prop))
  have E (d : T → ι → ℝ) (c : Continuous d) :
      Continuous fun t => extend r (a t) (d t) (z t) :=
    (L d c).sub (L _ continuous_const)
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((E (fun t i => (b t i - a t i).re) (by fun_prop)).prodMk
      (E (fun t i => (b t i - a t i).im) (by fun_prop)))

lemma bound (hr : 0 ≤ r) (z w : ℂ) :
    ‖shift r a b z - shift r a b w‖ ≤ 4 * r * dist z w := by
  have L (d : ι → ℝ) : dist (lower r a d z) (lower r a d w) ≤ r * dist z w := by
    unfold lower
    refine (sup_lip.dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
    rw [dist_sub_left, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le _ _ _) hr
  have E (d : ι → ℝ) : |extend r a d z - extend r a d w| ≤ 2 * (r * dist z w) := by
    rw [two_mul, ← Real.dist_eq]
    exact (dist_sub_sub_le _ _ _ _).trans (add_le_add (L d) (L 0))
  rw [show 4 * r * dist z w = 2 * (r * dist z w) + 2 * (r * dist z w) by ring]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (E _) (E _))

lemma agrees (hr : 0 ≤ r) (h : Matches r a b) (i : ι) :
    shift r a b (a i) = b i - a i := by
  have : Nonempty ι := ⟨i⟩
  have L (d : ι → ℝ) (hd : ∀ j, d j - d i ≤ r * dist (a j) (a i)) :
      lower r a d (a i) = d i := by
    refine le_antisymm (ciSup_le fun j => ?_) ?_
    · rw [dist_comm]
      exact sub_le_comm.mp (hd j)
    · simpa [lower] using (le_ciSup (finite_range (fun j => d j - r * dist (a i) (a j))).bddAbove i)
  unfold shift extend
  rw [L 0 (by simpa using fun j => mul_nonneg hr (dist_nonneg (x := a j) (y := a i)))]
  rw [L, L]
  · apply Complex.ext <;> simp
  · exact fun j => by
      rw [← Complex.sub_im]
      exact le_trans (Complex.im_le_norm _) (h.displacement j i)
  · exact fun j => by
      rw [← Complex.sub_re]
      exact le_trans (Complex.re_le_norm _) (h.displacement j i)

end Extension

/-- Extension of matchings.

`D` parametrizes pairs of configurations over the base T; they are unique
over each point up to (independent) reordering. If a sufficiently tight
match is possible over every point, we can continuously extend the
matches to homeomorphisms of ℂ. We specify them by

* a small relative-error bound for all vertical differences to the
  matched points;
* normalization for the identity match. -/
lemma interpolate (ι : Type) [Fintype ι] (ε : ℝ) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ {D T : Type} [TopologicalSpace D] [TopologicalSpace T]
      (p : D → T) (_ : IsProperMap p) (a b : D → ι → ℂ),
      Continuous a → Continuous b →
      (∀ x y, p x = p y → ∃ σ τ : Equiv.Perm ι,
        a y = a x ∘ σ ∧ b y = b x ∘ τ) →
      (∀ t, ∃ x, p x = t ∧ Matches r (a x) (b x)) →
      ∃ f : Motion T ℂ,
        (∀ x, Matches r (a x) (b x) → ∀ i z,
          Rel ε (z - a x i) (f.e (p x) z - b x i)) ∧
        (∀ x, a x = b x → ∀ z, f.e (p x) z = z) := by
  obtain ⟨r, hr, hre, hr', tiny⟩ :
      ∃ r : ℝ, 0 < r ∧ 4*r < ε ∧ 4*r < 1 ∧ 4*r*Nat.card (Equiv.Perm ι) < 1 := by
    have h : Tendsto (fun r : ℝ => 4*r) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (0 : ℝ)) ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (4 : ℝ)))
    have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
    exact (hp.and ((h.eventually (gt_mem_nhds he)).and
      ((h.eventually (gt_mem_nhds zero_lt_one)).and
      ((h.mul_const _).eventually (gt_mem_nhds (by simp)))))).exists
  refine ⟨r, hr, ?_⟩
  intro D T _ _ p hp a b ca cb uniq avail
  choose s ps hs using avail
  let d t := Extension.shift r (a (s t)) (b (s t))
  let S := {x | Matches r (a x) (b x)}
  have well (x) (hx : x ∈ S) (z) :
      d (p x) z = Extension.shift r (a x) (b x) z := by
    let y := s (p x)
    obtain ⟨σ,τ,hσ,hτ⟩ := uniq x y (ps (p x)).symm
    have h : Matches r (a x ∘ σ) (b x ∘ σ) := fun _ _ => hx _ _
    rw [← hσ] at h
    have hb : b y = b x ∘ σ := by
      have e : b y = (b x ∘ σ) ∘ τ.trans σ.symm := by rw [hτ]; ext; simp
      rw [e]
      apply h.unique hr.le (by linarith) tiny
      rw [← e]
      exact hs _
    change Extension.shift r (a y) (b y) z = _
    rw [hσ, hb, Extension.perm]
  have cd : Continuous (Function.uncurry d) := by
    have cl : IsClosed S := by
      unfold S Matches Rel
      simp_rw [ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    have h := (hp.comp cl.isClosedEmbedding_subtypeVal.isProperMap).prodMap
      (show IsProperMap (id : ℂ → ℂ) from isProperMap_id)
    apply (h.isClosedMap.isQuotientMap h.continuous
      (fun q => ⟨(⟨s q.1, hs q.1⟩, q.2), Prod.ext (ps _) rfl⟩)).continuous_iff.mpr
    refine (Extension.continuous (r := r)
      (ca.comp (continuous_subtype_val.comp continuous_fst))
      (cb.comp (continuous_subtype_val.comp continuous_fst)) continuous_snd).congr ?_
    exact fun q => (well q.1 q.1.property _).symm
  obtain ⟨f,hf⟩ := Motion.of_shift d cd (by positivity) hr'
    (fun _ => Extension.bound hr.le)
  refine ⟨f, ?_, ?_⟩
  · intro x hx i z
    apply Rel.mono _ hre.le
    rw [Rel, hf, well x hx]
    have e := Extension.bound (a := a x) (b := b x) hr.le z (a x i)
    rw [Extension.agrees hr.le hx, dist_eq_norm] at e
    convert e using 2
    ring
  · intro x h z
    have hx : Matches r (a x) (b x) := h ▸ Matches.refl hr.le _
    rw [hf, well x hx, h, Extension.self, add_zero]

end OAI.NumberTheory.Transcendence.PeriodRelations.Equisingularity
