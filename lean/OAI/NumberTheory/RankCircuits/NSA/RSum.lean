/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.REval

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open Growth HMeasure

/-!
# Sums and cardinality at a scale
-/

variable {I : Obj.{u}} {J : Obj.{v}} {G : Scale}

namespace Scale

theorem small_of_card_le [HFinite I] [G.Small J] (h : hcard I ≤ hcard J) : G.Small I := by
  have : (hcard I : ℝˢ) ≤ hcard J := by standardize with h; exact_mod_cast h
  exact ⟨inferInstance, by trop only [G.small_mod J,this]⟩

theorem small_of_injection [G.Small J] (f : I ⟶ᵢ J)
    (hf : ∀ x y, f x = f y → x = y) : G.Small I := by
  have hj := G.small_hFinite J
  have : HFinite I := by
    standardize with hj hf
    exact Finite.of_injective f (fun _ _ => hf _ _)
  exact small_of_card_le (J:=J) (by
    standardize with hj hf
    exact Nat.card_le_card_of_injective f (fun _ _ => hf _ _))

instance [G.Small I] (p : IPred I) : G.Small (ISub p) :=
  small_of_injection (J:=I) (opack ival) (by standardize; exact fun _ _ => Subtype.ext)

instance [G.Small I] [G.Small J] : G.Small (I ×ᵢ J) := by
  have := G.small_hFinite I
  have := G.small_hFinite J
  refine ⟨inferInstance,?_⟩
  have : (hcard (I ×ᵢ J) : ℝˢ) = hcard I * (hcard J : ℝˢ) := by standardize; simp
  rw [this]; exact (G.small_mod I).mul (G.small_mod J)


instance (α : Type u) [Finite α] : G.Small (fixed α) := by
  refine ⟨inferInstance,?_⟩
  have : (hcard (fixed α) : ℝˢ) = std (Nat.card α : ℝ) := by standardize; rfl
  rw [this]; trop

theorem Small.mono {H : Scale} (h : G.Small I) (e : G ≤ H) : H.Small I :=
  ⟨h.finite,h.mod.mono e⟩

theorem small_hFin {n : ℕˢ} (h : G.Mod n) : G.Small (HFin n) :=
  ⟨inferInstance,by simpa⟩

class Light (G : Scale) (s : HFinset I) : Prop where
  bound : G.Mod (HFinset.card s)

theorem light_mod (G : Scale) (s : HFinset I) [G.Light s] : G.Mod (HFinset.card s) :=
  Light.bound

instance [G.Small I] (s : HFinset I) : G.Light s := by
  have := G.small_hFinite I
  have h := HFinset.card_le s
  have : (HFinset.card s : ℝˢ) ≤ hcard I := by standardize with h; exact_mod_cast h
  exact ⟨by trop only [this,G.small_mod I]⟩

instance (s : HFinset I) [G.Light s] : G.ModMass (count s) :=
  ⟨by rw [mass_count]; exact G.light_mod _⟩

instance (priority := low) light_small (G : Scale) (s : HFinset I) [G.Light s] : G.Small (ISub (HFinset.pred s)) :=
  ⟨inferInstance,by rw [HFinset.hcard_sub]; exact G.light_mod s⟩


theorem light_of_subset {s t : HFinset I} [G.Light t] (h : s ⊆ t) : G.Light s := by
  have e : (HFinset.card s : ℝˢ) ≤ HFinset.card t := by
    standardize with h
    exact Nat.cast_le.mpr (Finset.card_le_card h)
  exact ⟨by trop only [G.light_mod t,e]⟩

instance (i : I) (s : HFinset I) [G.Light s] : G.Light (insert i s) := by
  have e : (HFinset.card (insert i s) : ℝˢ) ≤ HFinset.card s + 1 := by
    standardize
    classical
    exact_mod_cast Finset.card_insert_le ..
  exact ⟨by trop only [G.light_mod s,e]⟩

instance : G.Light (∅ : HFinset I) := by
  have e : (HFinset.card (∅ : HFinset I) : ℝˢ) = 0 := by standardize; simp
  exact ⟨by trop⟩

instance (i : I) : G.Light ({i} : HFinset I) := by
  have e : (HFinset.card ({i} : HFinset I) : ℝˢ) = 1 := by standardize; simp
  exact ⟨by trop⟩

instance (s : HFinset I) [t : Testable (ISub (HFinset.pred s))] : SlimSupport (count s) :=
  ⟨by unfold SupportObj; rwa [supp_count]⟩

abbrev sumOn (s : HFinset I) [G.Light s] (f : I → G.R) : G.R := reval (count s) f

abbrev sum [G.Small I] (f : I → G.R) : G.R :=
  letI := G.small_hFinite I
  sumOn (HFinset.univ I) f


section

@[legal] theorem legal_sumOn :
    Legal (fun (K : Obj.{u}) (s : HFinset K) [G.Light s] => sumOn (G:=G) s) := by legal

@[legal] theorem legal_sum :
    Legal (fun (K : Obj.{u}) [G.Small K] => sum (G:=G) (I:=K)) := by legal

end

section

variable (s : HFinset I) [G.Light s] {f g : I → G.R}

theorem sumOn_const (c : G.R) :
    sumOn s (fun _ => c) = G.res (HFinset.card s) * c := by
  rw [sumOn,reval_const,mass_count]

theorem sumOn_add (hf : Legal f) (hg : Legal g) :
    sumOn s (fun i => f i + g i) = sumOn s f + sumOn s g :=
  reval_add _ hf hg

theorem sumOn_sub (hf : Legal f) (hg : Legal g) :
    sumOn s (fun i => f i - g i) = sumOn s f - sumOn s g :=
  reval_sub _ hf hg

theorem sumOn_mul (c : G.R) (hf : Legal f) :
    sumOn s (fun i => c * f i) = c * sumOn s f :=
  reval_mul _ _ hf

theorem sumOn_mono (hf : Legal f) (hg : Legal g) (h : ∀ i ∈ s, f i ≤ g i) :
    sumOn s f ≤ sumOn s g :=
  reval_mono_on _ hf hg (by simpa)


theorem sumOn_congr (hf : Legal f) (hg : Legal g) (h : ∀ i ∈ s, f i = g i) :
    sumOn s f = sumOn s g :=
  reval_congr _ hf hg (by simpa)

theorem sumOn_nonneg (hf : Legal f) (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ sumOn s f := by
  rw [← reval_zero (count s)]
  exact sumOn_mono _ (by legal) hf h

theorem sumOn_approx {g : I → ℝˢ} (hg : Legal g)
    (h : ∀ i ∈ s, g i =ₐ[G.v] (f i).val) :
    hsumOn s g =ₐ[G.v] (sumOn s f).val :=
  reval_approx_on _ hg (by simpa)

theorem sumOn_res {g : I → ℝˢ} (hg : Legal g) (h : ∀ i ∈ s, G.Mod (g i)) :
    sumOn s (fun i => G.res (g i)) = G.res (hsumOn s g) :=
  reval_res_on _ hg (by simpa)

theorem sumOn_insert {i : I} (hi : i ∉ s) (hf : Legal f) :
    sumOn (insert i s) f = f i + sumOn s f := by
  obtain ⟨a,h⟩ := hf.approxRes_on (count (insert i s))
  rw [supp_count] at h
  have e : hsumOn (insert i s) a = a i + hsumOn s a := by
    standardize with hi
    classical
    simpa only [FMeasure.eval_count] using Finset.sum_insert (f:=a) hi
  rtrop only [e,h i (by simp),sumOn_approx s (by legal) (fun j hj => h j (by simp [hj])),
    sumOn_approx (insert i s) (by legal) h]


theorem sumOn_empty (hf : Legal f) : sumOn ∅ f = 0 := by
  rw [sumOn_congr _ hf (g:=fun _ => 0) (by legal)
      (fun i hi => (show False from (by standardize with hi; simp at hi)).elim)]
  exact reval_zero _

open Classical in
theorem sumOn_spike {i : I} (hi : i ∈ s) (c : G.R) :
    sumOn s (fun j => if i = j then c else 0) = c := by
  have h := sumOn_approx s
    (g:=fun j => if i = j then c.val else 0) (by legal)
    (f:=fun j => if i = j then c else 0) (fun j _ => by
      by_cases hij : i = j <;> simp only [hij,ite_true,ite_false] <;> rtrop)
  have e : hsumOn s (fun j => if i = j then c.val else 0) = c.val := by
    standardize with hi; simp [hi]
  rw [e] at h
  rtrop only [h]

theorem single_le_sumOn (hf : Legal f) (h : ∀ i ∈ s, 0 ≤ f i) {i : I} (hi : i ∈ s) :
    f i ≤ sumOn s f := by
  rw [← sumOn_spike s hi (f i)]
  apply sumOn_mono _ (by legal) hf
  intro j hj; split
  · exact le_of_eq (congrArg _ ‹_›)
  · exact h j hj


theorem sumOn_lt (hf : Legal f) (hg : Legal g)
    (h : ∀ i ∈ s, f i ≤ g i) (e : ∃ i ∈ s, f i < g i) :
    sumOn s f < sumOn s g := by
  obtain ⟨i,hi,hlt⟩ := e
  rw [← sub_pos, ← sumOn_sub s hg hf]
  exact lt_of_lt_of_le (sub_pos.mpr hlt) (single_le_sumOn _ (by legal)
    (fun i hi => sub_nonneg.mpr (h i hi)) hi)

end

section

variable [G.Small I] {f g : I → G.R}

theorem sum_const (c : G.R) :
    sum (fun _ : I => c) = G.res (hcard I) * c := by
  have := G.small_hFinite I
  simpa only [HFinset.card_univ] using sumOn_const (HFinset.univ I) c

theorem sum_add (hf : Legal f) (hg : Legal g) :
    sum (fun i => f i + g i) = sum f + sum g :=
  sumOn_add _ hf hg

theorem sum_sub (hf : Legal f) (hg : Legal g) :
    sum (fun i => f i - g i) = sum f - sum g :=
  sumOn_sub _ hf hg

theorem sum_mul (c : G.R) (hf : Legal f) :
    sum (fun i => c * f i) = c * sum f :=
  sumOn_mul _ _ hf

theorem sum_mono (hf : Legal f) (hg : Legal g) (h : ∀ i, f i ≤ g i) :
    sum f ≤ sum g :=
  sumOn_mono _ hf hg (fun i _ => h i)

theorem sum_nonneg (hf : Legal f) (h : ∀ i, 0 ≤ f i) : 0 ≤ sum f :=
  sumOn_nonneg _ hf (fun i _ => h i)


open Classical in
theorem sum_spike (i : I) (c : G.R) :
    sum (fun j => if i = j then c else 0) = c :=
  let _ := G.small_hFinite I
  sumOn_spike _ (HFinset.mem_univ i) c

theorem single_le_sum (hf : Legal f) (h : ∀ i, 0 ≤ f i) (i : I) : f i ≤ sum f :=
  let _ := G.small_hFinite I
  single_le_sumOn _ hf (fun i _ => h i) (HFinset.mem_univ _)

theorem sum_lt (hf : Legal f) (hg : Legal g)
    (h : ∀ i, f i ≤ g i) (e : ∃ i, f i < g i) :
    sum f < sum g :=
  let _ := G.small_hFinite I
  sumOn_lt _ hf hg (fun i _ => h i)
    (let ⟨i,hi⟩ := e; ⟨i,HFinset.mem_univ _,hi⟩)

theorem sum_approx [HFinite I] {g : I → ℝˢ} (hg : Legal g)
    (h : ∀ i, g i =ₐ[G.v] (f i).val) :
    hsum g =ₐ[G.v] (sum f).val :=
  sumOn_approx _ hg fun i _ => h i

theorem sum_res [HFinite I] {g : I → ℝˢ} (hg : Legal g) (h : ∀ i, G.Mod (g i)) :
    sum (fun i => G.res (g i)) = G.res (hsum g) :=
  sumOn_res _ hg fun i _ => h i

end
end Scale
end OAI.NumberTheory.RankCircuits.NSA
