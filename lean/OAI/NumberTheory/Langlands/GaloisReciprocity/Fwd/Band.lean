module

public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Top-frequency extraction

For CH compression in P8 Forward. Track exponential
polynomials of a nonnegative integer `m` with a degree `k`: each frequency is a
product of k letters from a spectrum. Distinguish a top letter λ and extract the
contribution λ^k of the all-top words.

This extraction is always multiplicative syntactically (on presented
polynomials). When λ^k is exposed, it respects equalities of functions.
Proved via shift eigenspaces.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

/-- Spectrum with distinguished letter. -/
structure Band (K : Type*) where
  letters : Multiset K
  peak : K
  mem : peak ∈ letters

namespace Band

variable {K : Type*} [Field K] (b : Band K)

/-- A non-peak word of length k with product z. -/
def Low (k : ℕ) (z : K) : Prop :=
  ∃ s : Multiset K, s.card = k ∧ s.prod = z ∧ (∀ a ∈ s, a ∈ b.letters) ∧ ∃ a ∈ s, a ≠ b.peak

/-- No interference at peak frequency. -/
def Exposed (k : ℕ) : Prop := ¬ b.Low k (b.peak ^ k)

variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Has a degree-k exponential polynomial presentation with indicated peak coefficient. -/
inductive Top (k : ℕ) : (ℕ → V) → V → Prop
  | peak (u : V) : Top k (fun m ↦ (b.peak ^ k) ^ m • u) u
  | low {z : K} (hz : b.Low k z) (u : V) : Top k (fun m ↦ z ^ m • u) 0
  | add {f g u v} (hf : Top k f u) (hg : Top k g v) : Top k (fun m ↦ f m + g m) (u + v)

variable {b} {k l : ℕ} {f g : ℕ → V} {u v : V}

lemma Low.single {z : K} (h : z ∈ b.letters) (hne : z ≠ b.peak) : b.Low 1 z :=
  ⟨{z}, by simp [h, hne]⟩

lemma Low.mul_aux {z : K} (hz : b.Low k z) (s : Multiset K)
    (hs : ∀ a ∈ s, a ∈ b.letters) : b.Low (k + s.card) (z * s.prod) := by
  obtain ⟨t, rfl, rfl, ht, a, ha, hne⟩ := hz
  refine ⟨t + s, by simp, by simp, ?_, a, Multiset.mem_add.mpr (.inl ha), hne⟩
  intro x hx
  exact (Multiset.mem_add.mp hx).elim (ht x) (hs x)

lemma Low.mul {z w : K} (hz : b.Low k z) (hw : b.Low l w) : b.Low (k + l) (z * w) := by
  obtain ⟨t, rfl, rfl, ht, _⟩ := hw
  exact hz.mul_aux t ht

lemma Low.mul_peak {z : K} (hz : b.Low k z) (l : ℕ) :
    b.Low (k + l) (z * b.peak ^ l) := by
  simpa using hz.mul_aux (Multiset.replicate l b.peak) (fun x hx ↦ by
    rw [(Multiset.mem_replicate.mp hx).2]
    exact b.mem)

lemma Low.peak_mul {z : K} (hz : b.Low k z) (l : ℕ) :
    b.Low (l + k) (b.peak ^ l * z) := by rw [add_comm, mul_comm]; exact hz.mul_peak _

namespace Top

lemma zero : b.Top k (fun _ ↦ (0 : V)) 0 := by
  simpa only [smul_zero] using (peak (b := b) (k := k) (0 : V))

lemma const (u : V) : b.Top 0 (fun _ ↦ u) u := by
  simpa using (peak (b := b) (k := 0) u)

lemma congr (h : b.Top k f u) (hfg : ∀ m, f m = g m) : b.Top k g u :=
  funext hfg ▸ h

lemma map (h : b.Top k f u) (p : V →ₗ[K] W) :
    b.Top k (fun m ↦ p (f m)) (p u) := by
  induction h with
  | peak u => simp only [map_smul]; exact peak _
  | low hz u => simp only [map_smul, map_zero]; exact low hz _
  | add _ _ h g => simp only [map_add]; exact h.add g

lemma sum {I : Type*} {s : Finset I} {f : I → ℕ → V} {u : I → V}
    (h : ∀ i ∈ s, b.Top k (f i) (u i)) :
    b.Top k (fun m ↦ ∑ i ∈ s, f i m) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (b := b) (k := k) (V := V))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (by simp [hj]))

lemma map₂ {Z : Type*} [AddCommGroup Z] [Module K Z] {g : ℕ → W} {w : W}
    (hf : b.Top k f u) (hg : b.Top l g w) (p : V →ₗ[K] W →ₗ[K] Z) :
    b.Top (k + l) (fun m ↦ p (f m) (g m)) (p u w) := by
  have bin (z w : K) (m : ℕ) (x : V) (y : W) :
      p (z ^ m • x) (w ^ m • y) = (z * w) ^ m • p x y := by
    rw [map_smul p, LinearMap.smul_apply, map_smul, smul_smul, mul_pow]
  induction hf with
  | add _ _ h h' =>
    simp only [map_add, LinearMap.add_apply]
    exact h.add h'
  | peak x =>
    induction hg with
    | add _ _ h h' => simp only [map_add]; exact h.add h'
    | peak y =>
      simp only [bin, ← pow_add]
      exact peak _
    | low hz y =>
      simp only [bin, map_zero]
      exact low (hz.peak_mul _) _
  | low hz x =>
    induction hg with
    | add _ _ h h' => simp only [map_add]; exact h.add h'
    | peak y =>
      simp only [bin, map_zero,
        LinearMap.zero_apply]
      exact low (hz.mul_peak _) _
    | low hz' y =>
      simp only [bin, map_zero]
      exact low (hz.mul hz') _

section algebra
variable {R : Type*} [Ring R] [Algebra K R] {f g : ℕ → R} {x y : R}

lemma mul (hf : b.Top k f x) (hg : b.Top l g y) :
    b.Top (k + l) (fun m ↦ f m * g m) (x * y) :=
  hf.map₂ hg (LinearMap.mul K R)

lemma mul_const (hf : b.Top k f x) (y : R) :
    b.Top k (fun m ↦ f m * y) (x * y) :=
  hf.mul (const y)

end algebra

open Module

lemma unique (hf : b.Top k f u) (hf' : b.Top k f v) (he : b.Exposed k) : u = v := by
  let T : End K (ℕ → V) := {
    toFun f i := f (i + 1)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  let w := b.peak ^ k
  let e (z : K) (x : V) (m : ℕ) := z ^ m • x
  let L := ⨆ z, ⨆ (_ : z ≠ w), T.eigenspace z
  have eigen (z : K) (x : V) : e z x ∈ T.eigenspace z := by
    rw [End.mem_eigenspace_iff]
    funext i
    change z ^ (i + 1) • x = z • (z ^ i • x)
    rw [pow_succ', mul_smul]
  have sub {f : ℕ → V} {u} (h : b.Top k f u) : f - e w u ∈ L := by
    induction h with
    | peak u =>
      rw [show (fun m ↦ (b.peak ^ k) ^ m • u) = e w u from rfl, sub_self]
      exact L.zero_mem
    | @low z hz u =>
      rw [show e w 0 = 0 from funext fun i ↦ smul_zero _, sub_zero]
      have hle : T.eigenspace z ≤ L :=
        le_iSup₂_of_le z (fun heq ↦ he (heq ▸ hz : b.Low k w)) le_rfl
      exact hle (eigen z u)
    | @add f g u v _ _ h h' =>
      change (f + g) - e w (u + v) ∈ L
      rw [show e w (u + v) = e w u + e w v from funext fun _ ↦ smul_add ..,
        add_sub_add_comm]
      exact L.add_mem h h'
  have hd : Disjoint (T.eigenspace w) L := T.eigenspaces_iSupIndep w
  have hL : e w u - e w v ∈ L := by
    simpa using L.sub_mem (sub hf') (sub hf)
  have hz : e w u - e w v = 0 :=
    Submodule.disjoint_def.mp hd _ ((T.eigenspace w).sub_mem (eigen w u) (eigen w v)) hL
  simpa [e] using congrFun (sub_eq_zero.mp hz) 0

end Top

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Band
