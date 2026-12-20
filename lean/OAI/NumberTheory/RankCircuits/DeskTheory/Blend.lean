module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Mount
public import OAI.NumberTheory.RankCircuits.DeskTheory.Family

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Ports Test Read)
variable {P : Ports} {v : Flavor K}

namespace Reel

structure Blend (s : ℝ) (x y z : Reel C Ω α) : Prop where
  left : x.port = z.port
  right : y.port = z.port
  mix {t : Clock} (ht : 0 ≤ t) :
    Mix s (x.shot t).cfg (y.shot t).cfg (z.shot t).cfg
  q {t : Clock} (ht : 0 ≤ t) :
    (z.shot t).q = (1-s)*(x.shot t).q + s*(y.shot t).q

variable {s : ℝ}

lemma Blend.refl (x : Reel C Ω α) (s : ℝ) : Blend s x x x :=
  ⟨rfl, rfl, fun _ => .refl _, fun _ => by ring⟩

lemma Blend.placeAt {x y z : Reel C Ω α} (h : Blend s x y z) (a b : ℝ) :
    Blend s (x.placeAt a) (y.placeAt b) (z.placeAt ((1-s)*a+s*b)) :=
  ⟨h.left,h.right,fun ht => mix_shift (h.mix ht) a b, fun ht => h.q ht⟩

lemma Blend.place {x y z : Reel C Ω α} (h : Blend s x y z) (a : ℝ) :
    Blend s (x.placeAt a) (y.placeAt a) (z.placeAt a) := by
  simpa only [show (1-s)*a+s*a = a by ring] using h.placeAt a a

lemma Blend.rename {x y z : Reel C Ω α} (h : Blend s x y z)
    (e : β ≃ α) (E : Ω' ≃ Ω) :
    Blend s (x.rename e E) (y.rename e E) (z.rename e E) :=
  ⟨by simp [Reel.rename,h.left], by simp [Reel.rename,h.right],
    fun t => (h.mix t).pull E, fun t => h.q t⟩

lemma Blend.pi {I : Type} [Fintype I] {Ω α : I → Type}
    {x y z : ∀ i, Reel C (Ω i) (α i)} (h : ∀ i, Blend s (x i) (y i) (z i)) :
    Blend s (pi x) (pi y) (pi z) where
  left := pi_port_congr (fun i => (h i).left)
  right := pi_port_congr (fun i => (h i).right)
  mix ht := by
    simp only [pi_cfg]
    exact Mix.sum (fun i _ => ((h i).mix ht).pull _)
  q ht := by
    simp only [pi_q, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (h i).q ht)

lemma Rail.blend [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} {M : ℝ → Reel C Ω α} {r}
    (h : Rail x M r) (hs : s ∈ Set.Ioo 0 1) (a b : ℝ) :
    Blend s (M a) (M b) (M ((1-s)*a+s*b)) := by
  have p := hs.1.le
  have q := sub_nonneg.mpr hs.2.le
  refine ⟨by rw [h.port,h.port], by rw [h.port,h.port], ?_, fun ht => ?_⟩
  · intro t ht
    have u := (h.joined ((1-s)*a) (s*b)).adv (smul_nonneg q ht) (smul_nonneg p ht)
    rw [(h.scaled q a).eq ht, (h.scaled p b).eq ht, ← add_smul, sub_add_cancel, one_smul] at u
    exact Push.mix hs u.push
  · rw [h.q,h.q,h.q]
    ring

end Reel

namespace Lab
variable [Finite Ω] [Nonempty Ω] (L : Lab C v P)

lemma mount_convex {x y z : Reel C Ω α} (hx : x.Roll) (hy : y.Roll) (hz : z.Roll)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (w : Reel.Blend s x y z)
    (h : ℝ) (t u : Test P α) (a b : ℝ) :
    L.mount z h (t + u.shift ((1-s)*a+s*b)) ≤
      (1-s)*L.mount x h (t + u.shift a) + s*L.mount y h (t + u.shift b) := by
  apply le_of_tendsto_of_tendsto (L.tendsto_mount hz h _)
    (((L.tendsto_mount hx h _).const_mul _).add ((L.tendsto_mount hy h _).const_mul _))
  filter_upwards [Clock.eventually_ge 0] with d hd
  unfold raw
  rw [w.left,w.right,w.q hd, mul_sub, mul_sub, ← add_sub_add_comm]
  exact sub_le_sub (L.meter_convex
    (mount_plug (hx.valid hd) h _) (mount_plug (hy.valid hd) h _) (mount_plug (hz.valid hd) h _)
    hs ((w.mix hd).add (.refl _)) t u a b) le_rfl

private lemma bounded_flat (f : ℝ → ℝ) (B : ℝ) (bd : ∀ b, f b ≤ B)
    (cv : ∀ (a b s : ℝ), s ∈ Set.Ioo 0 1 → f ((1-s)*a+s*b) ≤ (1-s)*f a+s*f b)
    (x y : ℝ) : f x = f y := by
  suffices w : ∀ x y, f x ≤ f y from le_antisymm (w _ _) (w _ _)
  intro x y
  have t : Tendsto (fun s => (1-s)*f y + s*B) (𝓝[>] 0) (𝓝 (f y)) := by
    have h : Continuous (fun s => (1-s)*f y+s*B) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi _))
  apply ge_of_tendsto t
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with s hs
  have h := cv y ((x-(1-s)*y)/s) s hs
  rw [mul_div_cancel₀ _ hs.1.ne', add_sub_cancel] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bd _) hs.1.le))

lemma mount_flat (M : ℝ → Reel C Ω α) (hr : ∀ a, (M a).Roll)
    (reach : ∀ a, (M 0).Reaches (M a))
    (step : ∀ a b (s : ℝ), s ∈ Set.Ioo 0 1 →
      Reel.Blend s (M a) (M b) (M ((1-s)*a+s*b)))
    (h : ℝ) (t : Test P α) (a : ℝ) :
    L.mount (M a) h t = L.mount (M 0) h t := by
  obtain ⟨B,u⟩ := L.mount_bound (M 0) (hr 0) h t
  refine bounded_flat (fun r => L.mount (M r) h t) B
    (fun r => u _ (hr r) (reach r)) ?_ a 0
  intro x y s hs
  simpa only [Test.zero_shift, add_zero] using L.mount_convex (hr x) (hr y) (hr _)
    ⟨hs.1.le,hs.2.le⟩ (step x y s hs) h t 0 0 0

end Lab

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
