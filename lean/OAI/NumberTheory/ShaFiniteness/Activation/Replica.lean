module

public import OAI.NumberTheory.ShaFiniteness.Tensor.Interface
public import OAI.NumberTheory.ShaFiniteness.Tensor.BlockAlgebra
public import OAI.NumberTheory.ShaFiniteness.Flags.Chamber

/-!
# The marker replica argument

At the site of a tensor model, states given by chamber prices are
replicable on disjoint blocks, with additive squared norms. The
replica lemma here is phrased for any invariant superadditive test
with linear growth.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Ops

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ} {s : Site w B}

namespace Ops.Site

def Marker (s : Site w B) (A : Finset ℕ) (x : s.X) : Prop :=
  ∃ y : V → s.X, (∀ v, s.meter.Ch A (y v)) ∧ s.price y = x

variable {A I : Finset ℕ} {x : s.X}

namespace Marker

lemma ch (h : s.meter.Ch A x) : s.Marker A x := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨_, fun _ => ⟨z,hz,rfl⟩, s.law.diag z⟩

lemma len_zero (h : s.Marker A x) : len x = 0 := by
  obtain ⟨y,hy,rfl⟩ := h
  rw [s.law.trace]
  refine Finset.sum_eq_zero fun v _ => ?_
  obtain ⟨_,_,h⟩ := hy v
  rw [← h, Meter.len_eval, mul_zero]


lemma fixed (h : s.Marker A x) {J : Set ℕ} {g : Gate} (hg : g.On J)
    (d : Disjoint J (A : Set ℕ)) :
    s.meter.act g x = x := by
  obtain ⟨y, hy, rfl⟩ := h
  rw [← s.law.act]
  exact congrArg _ (funext fun v => (hy v).fixed hg d)

lemma on (h : s.Marker A x) (T : TensorModel s) :
    T.block.On A x := by
  obtain ⟨y, hy, rfl⟩ := h
  exact T.price_on hy

lemma copy (h : s.Marker A x) (e : ℕ ↪ ℕ) :
    ∃ g : Gate, g.On ((A : Set ℕ) ∪ e '' (A : Set ℕ)) ∧
      s.Marker (A.map e) (s.meter.act g x) := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨g,hg,h⟩ := s.meter.realize_rename_id e A
  refine ⟨g,hg,_,fun v => ?_,s.law.act y g⟩
  obtain ⟨z,hz,he⟩ := hy v
  rw [← he, h z hz, Finset.coe_map]
  exact s.meter.ch_eval (hz.rename _)


lemma fresh (h : s.Marker A x) (d : Disjoint I A) (J : Finset ℕ) :
    ∃ (g : Gate), g.On (I : Set ℕ)ᶜ ∧
      ∃ K : Finset ℕ, Disjoint J K ∧ s.Marker K (s.meter.act g x) := by
  let k := (I ∪ J).sup id
  let e : ℕ ↪ ℕ := ⟨fun i => i + k + 1, fun _ _ h => by dsimp at h; omega⟩
  obtain ⟨g,hg,hg'⟩ := h.copy e
  have hmini : ∀ i, e i ∉ I ∪ J := by
    intro i hi
    have hle : i + k + 1 ≤ k := Finset.le_sup (f := id) hi
    omega
  refine ⟨g, hg.mono ?_, A.map e, ?_, hg'⟩
  · rintro _ (hi | ⟨i,_,rfl⟩)
    · exact Finset.disjoint_left.mp d.symm hi
    · exact fun h => hmini i (Finset.mem_union_left _ h)
  · apply Finset.disjoint_left.mpr
    intro _ hi hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hk
    exact hmini i (Finset.mem_union_right _ hi)


theorem replica (h : s.Marker A x) (T : TensorModel s) (d : Disjoint I A)
    (f : s.X → ℝ) (h0 : f 0 = 0)
    (hs : ∀ y z, f y + f z ≤ f (cadd y z))
    (hi : ∀ g : Gate, g.On (I : Set ℕ)ᶜ → f (s.meter.act g x) = f x)
    (C : ℝ) (hb : ∀ y, f y ≤ C * size y) :
    f x ≤ 0 := by
  have aux (n : ℕ) : ∃ y : s.X,
      n * f x ≤ f y ∧ size y ^ 2 = n * size x ^ 2 ∧ ∃ J : Finset ℕ, T.block.On J y := by
    induction n with
    | zero => exact ⟨0, by simp [h0], by simp, ∅, T.block.on_zero _⟩
    | succ n ih =>
      obtain ⟨y,hyf,hys,J,hy⟩ := ih
      obtain ⟨g,hg,K,hk,hx⟩ := h.fresh d J
      have hu := hx.on T
      refine ⟨cadd y (s.meter.act g x), ?_, ?_, J ∪ K, ?_⟩
      · push_cast; rw [add_mul, one_mul]
        exact (add_le_add hyf (hi g hg).ge).trans (hs _ _)
      · rw [size_sq_cadd, T.block.pair_eq (Finset.disjoint_coe.mpr hk) hy hu,
          hx.len_zero, hys, size_gateAct]
        push_cast; ring
      · rw [Finset.coe_union]
        exact (hy.mono Set.subset_union_left).cadd (hu.mono Set.subset_union_right)
  by_contra! hp
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (C * size x / f x))
  obtain ⟨hn,hc⟩ := max_lt_iff.mp hn
  obtain ⟨y,hy,hys,_⟩ := aux (n ^ 2)
  push_cast at hys hy
  rw [← mul_pow] at hys
  have he := (sq_eq_sq₀ (size_nonneg _) (mul_nonneg hn.le (size_nonneg _))).mp hys
  refine (div_lt_iff₀ hp).mp hc |>.not_ge ?_
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc, ← sq, mul_left_comm _ C, ← he]
  exact hy.trans (hb y)

end Marker
end Ops.Site
end OAI.NumberTheory.ShaFiniteness
