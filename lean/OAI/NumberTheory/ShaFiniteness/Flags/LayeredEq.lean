module

public import OAI.NumberTheory.ShaFiniteness.Flags.Layered

/-!
# Saturating layered inequalities
-/

public section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Filter Topology MeasureTheory

lemma frequently_nhdsLE_of_ae {P : ℝ → Prop} (h : ∀ᵐ t, P t) (a) :
    ∃ᶠ t in 𝓝[≤] a, P t := by
  intro hn
  obtain ⟨l,hl,hs⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp hn
  simpa only [Real.volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos,
    not_le.mpr hl] using measure_mono_null hs h

variable {X : Type*} [Flags X]

namespace Layered
variable {f g : X → ℝ}

lemma eq (hf : Layered f) (hg : Layered g)
    (ht : f (ind ⊤) = g (ind ⊤)) (x : X)
    (h : ∀ t, f (ind (cut x t)) = g (ind (cut x t))) : f x = g x :=
  le_antisymm (hf.le hg ht x (fun t => (h t).le)) (hg.le hf ht.symm x (fun t => (h t).ge))

lemma tight (hf : Layered f) (hg : Layered g) (cf : Continuous f) (cg : Continuous g)
    (ht : f (ind ⊤) = g (ind ⊤)) (x : X)
    (h : ∀ t, f (ind (cut x t)) ≤ g (ind (cut x t)))
    (k : g x ≤ f x) (a) :
    f (ind (cut x a)) = g (ind (cut x a)) := by
  let u (t : ℝ) := ind (cut x t)
  have e : (fun t => g (u t) - f (u t)) =
      layer (fun U => g (ind U) - f (ind U)) x := by
    ext t; simp only [u, layer, ht, sub_self, ite_self, sub_zero]
  have p := hg.sub hf x
  simp only [← e, le_antisymm (hf.le hg ht x h) k, sub_self] at p
  have q := (integral_eq_zero_iff_of_nonneg (fun t => sub_nonneg.mpr (h t)) p.1).mp p.2
  have c : Tendsto u (𝓝[≤] a) (𝓝 (u a)) := continuous_ind.tendsto' _ _ rfl |>.comp (cut_left x a)
  exact tendsto_nhds_unique_of_frequently_eq ((cf.tendsto _).comp c) ((cg.tendsto _).comp c)
    (frequently_nhdsLE_of_ae (q.mono fun _ eq => (sub_eq_zero.mp eq).symm) a)

lemma mul_const (hf : Layered f) (c : ℝ) : Layered (fun x => f x * c) := by
  simpa only [mul_comm _ c] using hf.const_mul c

end Layered

lemma pair_eq_prod (hr : rate X = 1) (x y : X)
    (h : ∀ t, pair (ind (cut x t)) y = len (cut x t) * len y) :
    pair x y = len x * len y :=
  (Layered.pair_left y).eq (Layered.len.mul_const (len y))
    (by simp [ind_top, pair_comm _ y, pair_anchor, len_anchor, hr]) x (by simpa only [len_ind])

lemma pair_eq_prod₂ (hr : rate X = 1) (x y : X)
    (h : ∀ s t, len (cut x s ⊓ cut y t) = len (cut x s) * len (cut y t)) :
    pair x y = len x * len y := by
  refine pair_eq_prod hr x y (fun s => ?_)
  rw [pair_comm, mul_comm, ← len_ind]
  exact pair_eq_prod hr _ _ fun t => by rw [pair_ind, len_ind, inf_comm, h, mul_comm]

end OAI.NumberTheory.ShaFiniteness
