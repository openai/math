/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open HMeasure Growth Classical

/-!
# Splitting and reindexing residue sums
-/

variable {I : Obj.{u}} {J : Obj.{v}} {G : Scale}

namespace HFinset

@[internal] def filter (p : IPred I) (s : HFinset I) : HFinset I := ★(s.filter p)

@[internal] def ofPred (p : IPred I) [h : HFinite (ISub p)] : HFinset I :=
  ★((show Set.Finite {i | p i} from h).toFinset)

@[simp] theorem mem_ofPred {p : IPred I} [HFinite (ISub p)] {i : I} :
    i ∈ ofPred p ↔ i ∈ p := by standardize; simp

@[simp] theorem mem_filter {p : IPred I} {s : HFinset I} {i : I} :
    i ∈ filter p s ↔ i ∈ s ∧ i ∈ p := by standardize; simp

@[simp] theorem mem_union {s t : HFinset I} {i : I} :
    i ∈ s ∪ t ↔ i ∈ s ∨ i ∈ t := by standardize; simp

@[simp] theorem mem_inter {s t : HFinset I} {i : I} :
    i ∈ s ∩ t ↔ i ∈ s ∧ i ∈ t := by standardize; simp

@[simp] theorem mem_sdiff {s t : HFinset I} {i : I} :
    i ∈ s \ t ↔ i ∈ s ∧ i ∉ t := by standardize; simp

end HFinset

theorem Legal.extend_on {k : I → J} (h : Legal k) (p : IPred I) [Testable (ISub p)] :
    ∃ f : I ⟶ᵢ J, ∀ i ∈ p, f i = k i := by
  obtain ⟨g,hg⟩ := Legal.internal (f := fun i : ISub p => k (ival i)) (by legal)
  have ne := arr_nonempty k
  obtain ⟨f,hf⟩ : ∃ f : I ⟶ᵢ J, ∀ i (h : i ∈ p), f i = g (isub i h) := by
    standardize with ne
    exact ⟨fun i => if hi : p i then g ⟨i,hi⟩ else ne.some i,fun _ hi => dite_eq_left hi⟩
  exact ⟨f,fun i hi => by rw [hf i hi,← hg]; exact congrArg _ (ival_isub ..)⟩

namespace Scale



instance (s t : HFinset I) [G.Light s] [G.Light t] : G.Light (s ∪ t) := by
  have e : (HFinset.card (s ∪ t) : ℝˢ) ≤ HFinset.card s + HFinset.card t := by
    standardize
    exact_mod_cast Finset.card_union_le ..
  exact ⟨by trop only [e,G.light_mod s,G.light_mod t]⟩

instance (s t : HFinset I) [G.Light s] : G.Light (s ∩ t) :=
  light_of_subset (t:=s) fun _ h => (HFinset.mem_inter.mp h).1

instance (s t : HFinset I) [G.Light s] : G.Light (s \ t) :=
  light_of_subset (t:=s) fun _ h => (HFinset.mem_sdiff.mp h).1

instance (p : IPred I) (s : HFinset I) [G.Light s] : G.Light (HFinset.filter p s) :=
  light_of_subset (t:=s) fun _ h => (HFinset.mem_filter.mp h).1

instance (p : IPred I) [HFinite (ISub p)] [G.Small (ISub p)] : G.Light (HFinset.ofPred p) := by
  have e : HFinset.pred (HFinset.ofPred p) = p := ipred_ext (by simp)
  exact ⟨by rw [← HFinset.hcard_sub, e]; exact G.small_mod _⟩


section
variable {s : HFinset I} {t : HFinset J} [G.Light s] [G.Light t]

theorem sumOn_bij (k : I → J) (hk : Legal k)
    (into : ∀ i ∈ s, k i ∈ t)
    (inj : ∀ i ∈ s, ∀ i' ∈ s, k i = k i' → i = i')
    (surj : ∀ j ∈ t, ∃ i ∈ s, k i = j)
    {f : I → G.R} {g : J → G.R} (hg : Legal g)
    (eq : ∀ i ∈ s, f i = g (k i)) :
    sumOn s f = sumOn t g := by
  wlog internal : IsInternal k generalizing k
  · obtain ⟨f,hf⟩ := hk.extend_on (HFinset.pred s)
    simp only [HFinset.mem_pred] at hf
    exact this f (by legal) (fun i hi => hf i hi ▸ into i hi)
      (fun i hi j hj => by rw [hf i hi, hf j hj]; exact inj i hi j hj)
      (fun j hj => by obtain ⟨i,hi,e⟩ := surj j hj; exact ⟨i,hi,(hf i hi).trans e⟩)
      (fun i hi => by rw [hf i hi]; exact eq i hi) ⟨_,rfl⟩
  obtain ⟨k,rfl⟩ := internal
  obtain ⟨b,h⟩ := hg.approxRes_on (count t)
  rw [supp_count] at h
  have a := sumOn_approx s (f:=f) (g:=fun i => b (k i)) (by legal)
    (fun i hi => by rw [eq i hi]; exact h _ (into _ hi))
  have e : hsumOn s (fun i => b (k i)) = hsumOn t b := by
    standardize with into inj surj
    exact Finset.sum_bij (fun i _ => k i) into inj
      (fun j hj => let ⟨i,hi,e⟩ := surj j hj; ⟨i,hi,e⟩) (fun _ _ => rfl)
  rtrop only [a,e,sumOn_approx t (by legal) h]

theorem sum_bij [G.Small I] [G.Small J] (k : I → J) (hk : Legal k)
    (bij : Function.Bijective k)
    {f : I → G.R} {g : J → G.R} (hg : Legal g)
    (eq : ∀ i, f i = g (k i)) :
    sum f = sum g := by
  exact sumOn_bij k hk (by simp) (fun _ _ _ _ h => bij.1 h)
    (by simpa using (fun j => bij.2 j)) hg (fun i _ => eq i)

end

-- Sum restricting to a subtype
theorem sum_subtype
    {p : IPred I} [G.Small (ISub p)]
    {s : HFinset I} [G.Light s]
    (e : ∀ i, i ∈ p ↔ i ∈ s) {f : I → G.R} (hf : Legal f) :
    sum (fun x : ISub p => f (ival x)) = sumOn s f := by
  have := G.small_hFinite (ISub p)
  exact sumOn_bij ival (by legal) (fun x _ => (e _).mp (ival_mem x))
    (fun _ _ _ _ => ival_inj)
    (fun i hi => ⟨isub i ((e i).mpr hi),HFinset.mem_univ _,ival_isub ..⟩)
    hf (fun _ _ => rfl)

section
variable {s t : HFinset I} [G.Light s] [G.Light t] {f : I → G.R}

theorem sumOn_union (hf : Legal f) (h : ∀ i ∈ s, i ∉ t) :
    sumOn (s ∪ t) f = sumOn s f + sumOn t f := by
  obtain ⟨a,ha⟩ := hf.approxRes_on (count (s ∪ t))
  rw [supp_count] at ha
  have A := sumOn_approx s (by legal) (fun i hi => ha i (HFinset.mem_union.mpr (.inl hi)))
  have B := sumOn_approx t (by legal) (fun i hi => ha i (HFinset.mem_union.mpr (.inr hi)))
  have C := sumOn_approx (s ∪ t) (by legal) ha
  have e : hsumOn (s ∪ t) a = hsumOn s a + hsumOn t a := by
    standardize with h
    exact Finset.sum_union (Finset.disjoint_left.mpr h)
  rtrop only [e,A,B,C]


theorem sumOn_sdiff (hf : Legal f) (h : s ⊆ t) :
    sumOn (t \ s) f + sumOn s f = sumOn t f := by
  have e : t \ s ∪ s = t := by standardize with h; exact Finset.sdiff_union_of_subset h
  simpa only [e] using
    (sumOn_union (s:=t \ s) (t:=s) hf (fun i hi => (HFinset.mem_sdiff.mp hi).2)).symm

theorem sumOn_subset (hf : Legal f) (h : s ⊆ t) (z : ∀ i ∈ t, i ∉ s → f i = 0) :
    sumOn s f = sumOn t f := by
  rw [← sumOn_sdiff hf h]
  rw [sumOn_congr (t \ s) hf (g:=fun _ => 0) (by legal)
    (fun i hi => (HFinset.mem_sdiff.mp hi).elim (z i)),sumOn_const,mul_zero,zero_add]

theorem sumOn_le_of_subset (hf : Legal f) (h : s ⊆ t) (z : ∀ i ∈ t, i ∉ s → 0 ≤ f i) :
    sumOn s f ≤ sumOn t f := by
  rw [← sumOn_sdiff hf h]
  exact le_add_of_nonneg_left (sumOn_nonneg _ hf (fun i hi =>
    (HFinset.mem_sdiff.mp hi).elim (z i)))


theorem sumOn_mask {p : I → Prop} [DecidablePred p] (hp : Legal p)
    (e : ∀ i, i ∈ s ↔ i ∈ t ∧ p i) (hf : Legal f) :
    sumOn t (fun i => if p i then f i else 0) = sumOn s f :=
  (sumOn_subset (by legal : Legal (fun i => if p i then f i else 0))
      (show s ⊆ t from fun i hi => ((e i).mp hi).1)
      (fun i hi n => ite_eq_right (fun pi => n ((e i).mpr ⟨hi,pi⟩)))).symm.trans
    (sumOn_congr s (by legal) hf (fun i hi => ite_eq_left (((e i).mp hi).2)))

theorem sum_mask [G.Small I] {p : I → Prop} [DecidablePred p] (hp : Legal p)
    (e : ∀ i, i ∈ s ↔ p i) (hf : Legal f) :
    sum (fun i => if p i then f i else 0) = sumOn s f :=
  sumOn_mask hp (by simpa) hf

end

-- Products and dependent sums

instance (s : HFinset I) (t : HFinset J) [G.Light s] [G.Light t] :
    G.Light (HFinset.product s t) := by
  have e : (HFinset.card (HFinset.product s t) : ℝˢ) =
      (HFinset.card s : ℝˢ) * HFinset.card t := by standardize; simp
  exact ⟨by rw [e]; exact (G.light_mod s).mul (G.light_mod t)⟩


theorem sumOn_product
    (s : HFinset I) (t : HFinset J) [G.Light s] [G.Light t]
    {f : (I ×ᵢ J) → G.R} (hf : Legal f) :
    sumOn (HFinset.product s t) f = sumOn s (fun i => sumOn t (fun j => f (ipair i j))) := by
  obtain ⟨a,h⟩ := hf.approxRes_on (count (HFinset.product s t))
  rw [supp_count] at h
  have e : hsumOn (HFinset.product s t) a =
      hsumOn s (fun i => hsumOn t (fun j => a (ipair i j))) := by
    standardize; exact Finset.sum_product s t a
  rtrop only [e,sumOn_approx (HFinset.product s t) (by legal) h,
    sumOn_approx s (by legal) (fun i hi => sumOn_approx t (by legal) (fun j hj => h (ipair i j)
      (by standardize with hi hj; exact Finset.mem_product.mpr ⟨hi,hj⟩)))]

theorem sum_prod
    [G.Small I] [G.Small J]
    {f : (I ×ᵢ J) → G.R} (hf : Legal f) :
    sum f = sum (fun i => sum (fun j => f (ipair i j))) := by
  have := G.small_hFinite I
  have := G.small_hFinite J
  have e : HFinset.product (HFinset.univ I) (HFinset.univ J) = HFinset.univ _ := by
    standardize; ext; simp
  simpa only [e] using sumOn_product (HFinset.univ I) (HFinset.univ J) hf


section
variable [G.Small I] {B : I ⟶ᵢ fixed (Type v)}
  [h : ∀ i, G.Small (B i)]

instance : G.Small (ISigma B) := by
  have hi := G.small_hFinite I
  have hb : ∀ i, HFinite (B i) := fun i => G.small_hFinite _
  constructor
  · standardize with hi hb; infer_instance
  · have e : (hcard (ISigma B) : ℝˢ) = hsum (fun i => hcard (B i)) := by
      standardize with hb
      let := Fintype.ofFinite I
      rw [Nat.card_sigma, Nat.cast_sum]
      rfl
    rw [e]
    exact heval_mod _ (by legal) (fun i _ => G.small_mod _)

theorem sum_sigma
    {f : ISigma B → G.R} (hf : Legal f) :
    sum f = sum (fun i => sum (fun j => f (ISigma.mk i j))) := by
  have := G.small_hFinite I
  have : ∀ i, HFinite (B i) := fun i => G.small_hFinite _
  have := G.small_hFinite (ISigma B)
  obtain ⟨a,h⟩ := hf.approxRes
  have e : hsum a = hsum (fun i => hsum (fun j => a (ISigma.mk i j))) := by
    standardize
    simp only [FMeasure.eval_count]
    rw [Finset.sum_sigma' (f:=fun i j => a ⟨i,j⟩)]
    congr 1
    ext; simp
  rtrop only [e,sum_approx (by legal) h,
    sum_approx (by legal) (fun i => sum_approx (by legal) (fun j => h (ISigma.mk i j)))]

end


end Scale

section
variable [Testable I] (μ : HMeasure I) [G.ModMass μ]

theorem mass_mul_rexpect_normalize (h : 0 < mass μ) {f : I → G.R} (hf : Legal f) :
    G.res (mass μ) * rexpect (normalize μ h) f = reval μ f := by
  obtain ⟨a,ha,rfl⟩ := hf.liftRes
  let P := normalize μ h
  have m := heval_mod (HDist.measure P) (by legal) (fun i _ => ha i)
  have e : mass μ * heval (HDist.measure P) a = heval μ a := by
    rw [show heval (HDist.measure P) a = _ from heval_normalize μ h (by legal)]
    exact mul_div_cancel₀ _ h.ne'
  change G.res _ * reval (HDist.measure P) _ = _
  rw [reval_res _ (by legal) ha, reval_res μ (by legal) ha, ← Scale.res_mul (G.mod_mass μ) m, e]

theorem rexpect_normalize (h : 0 < mass μ) (m : G.res (mass μ) ≠ 0)
    {f : I → G.R} (hf : Legal f) :
    rexpect (normalize μ h) f = reval μ f / G.res (mass μ) := by
  rw [eq_div_iff m,mul_comm]; exact mass_mul_rexpect_normalize μ h hf

end


theorem Scale.light_card_pos (G : Scale) {s : HFinset I} [G.Light s] (h : ∃ i, i ∈ s) :
    0 < G.res (HFinset.card s) := by
  have e : 1 ≤ (HFinset.card s : ℝˢ) := by
    standardize with h; exact_mod_cast Finset.card_pos.mpr h
  rtrop only [G.light_mod s,e]

theorem Scale.small_card_pos (G : Scale) (I : Obj) [G.Small I] [Nonempty I] :
    0 < G.res (hcard I) := by
  have := G.small_hFinite I
  rw [← HFinset.card_univ]
  exact G.light_card_pos ⟨Classical.ofNonempty,HFinset.mem_univ _⟩

theorem rexpect_uniform [Testable I] (s : HFinset I) [G.Light s] (h)
    {f : I → G.R} (hf : Legal f) :
    rexpect (HDist.uniform s h) f = Scale.sumOn s f / G.res (HFinset.card s) := by
  have m : 0 < mass (count s) := exists_mem_supp.mp (by simpa)
  have e : HDist.uniform s h = normalize (count s) m := by standardize; rfl
  rw [e, rexpect_normalize _ _ _ hf, mass_count]
  rw [mass_count]; exact (G.light_card_pos h).ne'

theorem rexpect_unif [Testable I] [G.Small I] [HFinite I] [Nonempty I]
    {f : I → G.R} (hf : Legal f) :
    rexpect (HDist.unif I) f = Scale.sum f / G.res (hcard I) := by
  rw [HDist.unif, rexpect_uniform _ _ hf, HFinset.card_univ]

end OAI.NumberTheory.RankCircuits.NSA
