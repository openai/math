module

public import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Outer support realized by blocks
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify

open Filter Topology Set

private lemma convex_mid {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    (h : ∀ x ∈ s, ∀ y ∈ s, ((2:ℝ)⁻¹) • (x+y) ∈ s) :
    Convex ℝ (closure s) := by
  -- On a chord, straddle the target as tightly as possible.
  intro x hx y hy a b ha hb hab
  let f (t : ℝ) := (1-t) • x + t • y
  let T := f ⁻¹' closure s
  have hc : IsClosed T := isClosed_closure.preimage (by unfold f; fun_prop)
  rw [show a=1-b by linarith]; change b ∈ T
  obtain ⟨u, ⟨⟨u0, ub⟩, fu⟩, um⟩ :=
    ((isCompact_Icc (a := 0) (b := b)).inter_right hc).exists_isGreatest
      ⟨0,⟨le_rfl,hb⟩,by simpa [T,f]⟩
  obtain ⟨v, ⟨⟨bv, v1⟩, fv⟩, vm⟩ :=
    ((isCompact_Icc (a := b) (b := 1)).inter_right hc).exists_isLeast
      ⟨1,⟨by linarith,le_rfl⟩,by simpa [T,f]⟩
  have hm : (u+v)/2 ∈ T := by
    change f _ ∈ closure s
    rw [show f ((u+v)/2) = (2:ℝ)⁻¹ • (f u + f v) by unfold f; module]
    let m (z : E × E) := (2:ℝ)⁻¹ • (z.1 + z.2)

    have mk : MapsTo m (s ×ˢ s) s := fun _ e => h _ e.1 _ e.2
    exact mk.closure (by unfold m; fun_prop)
      (show (f u, f v) ∈ closure (s ×ˢ s) by rw [closure_prod_eq]; exact ⟨fu,fv⟩)
  have : b = u := by
    rcases le_total ((u+v)/2) b with e|e
    · linarith [um (show (u+v)/2 ∈ _ from ⟨⟨by linarith,e⟩,hm⟩)]
    · linarith [vm (show (u+v)/2 ∈ _ from ⟨⟨e,by linarith⟩,hm⟩)]
  rwa [this]

universe u
variable {B : Type u} {I : Type}

/-- Block rates and densities, closed under superadditive packing. -/
structure Packs (n : B → ℕ) (z : B → ℝ × (I → ℝ)) : Prop where
  pos : ∀ b, 0 < n b
  nn : ∀ b, 0 ≤ (z b).2
  mix : ∀ b c, ∃ d, n d = n b + n c ∧
    (n b : ℝ) • z b + (n c : ℝ) • z c ≤ (n d : ℝ) • z d

namespace Packs

variable {n : B → ℕ} {z : B → ℝ × (I → ℝ)}

theorem pack (h : Packs n z) (b : B) {k : ℕ} (hk : 0 < k) :
    ∃ c, n c = n b * k ∧ z b ≤ z c := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨b,by simp,le_rfl⟩

  | succ k _ ih =>
    obtain ⟨c,e,hc⟩ := ih
    obtain ⟨d,ed,hd⟩ := h.mix c b
    refine ⟨d, by rw [ed,e,Nat.mul_succ],
      (smul_le_smul_iff_of_pos_left (show 0 < (n d:ℝ) by exact_mod_cast h.pos d)).mp ?_⟩
    apply le_trans _ hd
    rw [ed,Nat.cast_add,add_smul]
    exact add_le_add (smul_le_smul_of_nonneg_left hc (by positivity)) le_rfl

variable [Fintype I]

theorem hypograph (h : Packs n z) :
    Convex ℝ (closure {x | ∃ b, x ≤ z b}) := by
  apply convex_mid
  rintro x ⟨b,hx⟩ y ⟨c,hy⟩
  obtain ⟨b',e,hb⟩ := h.pack b (h.pos c)
  obtain ⟨c',e',hc⟩ := h.pack c (h.pos b)
  obtain ⟨d,ed,hd⟩ := h.mix b' c'
  refine ⟨d, (smul_le_smul_iff_of_pos_left (show 0 < (n d:ℝ) by exact_mod_cast h.pos d)).mp ?_⟩
  apply le_trans _ hd
  rw [ed,e',mul_comm (n c), ← e,Nat.cast_add,smul_smul]
  rw [show ((n b':ℝ)+n b')*2⁻¹=n b' by ring, smul_add]
  exact add_le_add (smul_le_smul_of_nonneg_left (hx.trans hb) (by positivity))
    (smul_le_smul_of_nonneg_left (hy.trans hc) (by positivity))


variable [Nonempty B] {P : ℝ} {L : I → ℝ}

/-- Orthant slope inequality means a point in the downward hypograph. -/
theorem hyp_mem (h : Packs n z) (hp : ∀ b, (z b).1 ≤ P)
    (hs : ∀ᶠ v in 𝓝 (0 : I → ℝ), 0 ≤ v → ∀ t,
      (∀ b, (z b).1 + ∑ i, (z b).2 i * v i ≤ t) → P + ∑ i, L i * v i ≤ t) :
    (P,L) ∈ closure {x | ∃ b, x ≤ z b} := by
  classical
  by_contra hn
  obtain ⟨f,a,fa,ha⟩ := geometric_hahn_banach_closed_point h.hypograph isClosed_closure hn
  have fn (x) (hx : 0 ≤ x) : 0 ≤ f x := by
    by_contra! he
    let b : B := Classical.ofNonempty
    obtain ⟨t,tp,ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ a - f (z b) < t * -f x := by
      obtain ⟨t,ht⟩ := exists_nat_gt ((a - f (z b)) / -f x)
      exact ⟨t,by positivity,(div_lt_iff₀ (by linarith)).mp ht⟩
    have := fa (z b - t • x)
      (subset_closure ⟨b,sub_le_self _ (smul_nonneg tp hx)⟩)
    rw [map_sub,map_smul,smul_eq_mul] at this
    linarith

  let c := f (1,0)
  let w (i : I) := f (0, Pi.single i 1)
  have wn : 0 ≤ w := fun i => fn _ ⟨le_rfl,fun j => by simp [Pi.single_apply]; split <;> simp⟩
  have tf : Tendsto (fun t : ℝ => t • w) (𝓝[>] 0) (𝓝 0) := by
    have e : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using e.smul_const w
  have sm : ∀ᶠ t in 𝓝[>] (0:ℝ), t*c ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds
      ((continuous_id.mul_const c).continuousAt.eventually (ge_mem_nhds (by simp)))
  obtain ⟨t,ht,tc,hs'⟩ := ((eventually_mem_nhdsWithin).and (sm.and (tf.eventually hs))).exists
  change 0 < t at ht
  have key (p : ℝ) (d : I → ℝ) :
      p + ∑ i, d i * (t • w) i = (1-t*c)*p + t * f (p,d) := by
    have e : (p,d) = p • (1,0) + ∑ i, d i • ((0:ℝ), Pi.single i (1:ℝ)) := by
      ext <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
    rw [e,map_add,map_smul,map_sum]
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,w,c,mul_add,Finset.mul_sum]
    simp_rw [mul_left_comm _ t]
    ring

  apply not_le_of_gt (show (1-t*c)*P + t*a < P + ∑ i, L i * (t • w) i by
    rw [key]; gcongr)
  refine hs' (smul_nonneg ht.le wn) _ fun b => ?_
  rw [key]
  exact add_le_add (mul_le_mul_of_nonneg_left (hp b) (sub_nonneg.mpr tc))
    (mul_le_mul_of_nonneg_left (fa _ (subset_closure ⟨b,le_refl (z b)⟩)).le ht.le)

/-- Realize orthant support by near-optimal blocks. Compactness for
densities follows from a common positive price perturbation. -/
theorem extract (h : Packs n z) (hp : ∀ b, (z b).1 ≤ P)
    (hs : ∀ᶠ v in 𝓝 (0 : I → ℝ), 0 ≤ v → ∀ t,
      (∀ b, (z b).1 + ∑ i, (z b).2 i * v i ≤ t) → P + ∑ i, L i * v i ≤ t)
    {ε C : ℝ} (he : 0 < ε) (hc : ∀ b, (z b).1 + ∑ i, (z b).2 i * ε ≤ C) :
    ∃ d, 0 ≤ d ∧ L ≤ d ∧ ∃ b : ℕ → B, Tendsto (n ∘ b) atTop atTop ∧
      Tendsto (fun k => (z (b k)).1) atTop (𝓝 P) ∧
      Tendsto (fun k => (z (b k)).2) atTop (𝓝 d) := by
  obtain ⟨a,am,al⟩ := mem_closure_iff_seq_limit.mp (h.hyp_mem hp hs)
  have (k : ℕ) : ∃ b, a k ≤ z b ∧ k ≤ n b := by
    obtain ⟨c,e⟩ := am k
    obtain ⟨b,bn,bz⟩ := h.pack c (Nat.succ_pos k)
    refine ⟨b,e.trans bz,?_⟩
    rw [bn]; nlinarith [h.pos c]
  choose b bz bn using this
  have bp : Tendsto (fun k => (z (b k)).1) atTop (𝓝 P) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le al.fst_nhds tendsto_const_nhds
      (fun k => (bz k).1) (fun _ => hp _)

  have box : ∀ᶠ k in atTop, (z (b k)).2 ∈ Icc 0 (fun _ => (C-P+1)/ε) := by
    filter_upwards [bp.eventually (le_mem_nhds (sub_one_lt P))] with k hk
    change P - 1 ≤ (z (b k)).1 at hk
    refine ⟨h.nn _,fun i => (le_div_iff₀ he).mpr ?_⟩
    refine (Finset.single_le_sum (f := fun j => (z (b k)).2 j * ε)
      (fun j _ => mul_nonneg (h.nn _ j) he.le) (Finset.mem_univ i)).trans ?_
    linarith [hc (b k)]
  obtain ⟨d,dm,j,jm,jd⟩ := isCompact_Icc.tendsto_subseq' box.frequently
  have bt : Tendsto (n ∘ b) atTop atTop := tendsto_atTop_mono bn tendsto_id
  refine ⟨d,dm.1,?_,b ∘ j,bt.comp jm.tendsto_atTop,bp.comp jm.tendsto_atTop,jd⟩
  exact le_of_tendsto_of_tendsto' (al.snd_nhds.comp jm.tendsto_atTop) jd (fun k => (bz (j k)).2)

end Packs
end OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify
