module

public import OAI.NumberTheory.Langlands.IsRankSub.RankSubspace
public import OAI.NumberTheory.Langlands.RankLimit.Relaxes.Relax
import OAI.NumberTheory.Langlands.UFrame.ClosedRange
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Restriction to the image of a scaled rank limit

For landing Search in arithmetic, rank normalization is done *before*
taking the arithmetic limit (tensoring by neutral bundles). Search wants
an actual rank limit of the original lattices with rescaled rank. Simply
take the range in the new target. To know the relaxed degree is still
correct we must also recover, **inside the image before passing to the
limit**, any one image output with finite cost in the target. This is
a general argument if we have sufficiently many optimizers in each image.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.RankLimit

open Filter hiding map_top map_sup map_inf
open scoped _root_.Topology

variable {I : Type} {U : UFrame I}
    {L : I → Type} {r : I → ℝ} {N : Type}
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, Ranked (L i)]
    [CompleteLattice N] [Ranked N]

section
variable [U.CI] (g : RankLimit U L r N)

theorem hull : IsRankSub (Set.range g) where
  bot_mem := ⟨⊥, map_bot g⟩
  top_mem := ⟨⊤, map_top g⟩
  sup_mem := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨_, map_sup g x y⟩
  inf_mem := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨_, map_inf g x y⟩
  closed := by
    let := Ranked.metricSpace N
    exact U.closed_range g (fun i x y => r i * rdist x y)
      fun x y => by rw [dist_eq_rdist]; exact g.tendsto_rdist x y

def berth : RankLimit U L r g.hull.Space where
  toFun x := ⟨g x, x, rfl⟩
  map_top' := g.hull.emb_injective (map_top g)
  map_bot' := g.hull.emb_injective (map_bot g)
  map_sup' x y := g.hull.emb_injective (map_sup g x y)
  map_inf' x y := g.hull.emb_injective (map_inf g x y)
  nonneg := g.nonneg
  tendsto_rk' := g.tendsto_rk

theorem berth_surjective : Function.Surjective g.berth := by
  rintro ⟨_, x,rfl⟩
  exact ⟨x,rfl⟩

end

variable {M : I → Type} [∀ i, Lattice (M i)] [∀ i, BoundedOrder (M i)]
  [∀ i, Ranked (M i)] (g : RankLimit U M (fun _ => 1) N)
  (t : ∀ i, RankHom (L i) (M i))

def afterOne : RankLimit U L (fun i => (t i).scale) N where
  toFun x := g (fun i => t i (x i))
  map_top' := by simp; exact map_top g
  map_bot' := by simp; exact map_bot g
  map_sup' _ _ := by simp_rw [Pi.sup_apply, map_sup]; exact map_sup g _ _
  map_inf' _ _ := by simp_rw [Pi.inf_apply, map_inf]; exact map_inf g _ _
  nonneg := .of_forall fun i => (t i).scale_nonneg
  tendsto_rk' x := by
    simpa only [one_mul, RankHom.rk_apply] using g.tendsto_rk (fun i => t i (x i))

variable [U.CI] {d : ∀ i, L i → EReal} {b : ∀ i, M i → EReal} {e : N → EReal}

theorem berth_relaxes
    (h : g.Relaxes b e) (he : ∀ x, e x ≠ ⊤)
    (cost : ∀ᶠ i in U.f, ∀ x, b i (t i x) = ((t i).scale : EReal) * d i x)
    (opt : ∀ᶠ i in U.f, ∀ (x : L i) (k : ℕ), ∃ y : L i, ∀ z : M i,
      b i z + ↑(-(k * rdist (t i x) z)) ≤
      b i (t i y) + ↑(-(k * rdist (t i x) (t i y)))) :
    (g.afterOne t).berth.Relaxes d (e ∘ (g.afterOne t).hull.emb) := by
  let u (x : ∀ i, L i) i := t i (x i)
  constructor
  · intro x
    obtain ⟨r,hr,ht⟩ := h.upper (u x)
    exact ⟨r,hr,ht.congr' (cost.mono fun i hi => by simpa using hi (x i))⟩
  intro v hv
  obtain ⟨x,rfl⟩ := (g.afterOne t).berth_surjective v
  let low := e (g (u x))
  obtain ⟨z,hz,ht⟩ := h.attain (g (u x)) hv
  simp only [EReal.coe_one, one_mul] at ht
  let fee (i) (k : ℕ) (z : M i) := b i z + ↑(-(k * rdist (u x i) z))
  have cont {z : ∀ i, M i} {p} (hz : Tendsto (fun i => b i (z i)) U.f (𝓝 p)) (k : ℕ) :
      Tendsto (fun i => fee i k (z i)) U.f (𝓝 (p + ↑(-(k * rdist (g (u x)) (g z))))) := by
    have hd := g.tendsto_rdist (u x) z
    simp only [one_mul] at hd
    have hp := hz.prodMk_nhds (EReal.tendsto_coe.mpr (hd.const_mul (k : ℝ)).neg)
    exact (EReal.continuousAt_add (by right; exact EReal.coe_ne_bot _)
      (by right; exact EReal.coe_ne_top _)).tendsto.comp hp
  let P i (m : ℕ × ℚ) y :=
    ((m.2 : ℝ) : EReal) < low → ((m.2 : ℝ) : EReal) ≤ fee i m.1 (t i y)
  obtain ⟨y,hy⟩ := U.saturation (P := P) <| by
    intro s
    let k := s.sup Prod.fst
    have ht := cont ht k
    rw [hz, rdist_self, mul_zero, neg_zero, EReal.coe_zero, add_zero] at ht
    choose y hy using U.eventually_exists.mp (opt.mono fun i hi => hi (x i) k)
    have each (m : ℕ × ℚ) (hm : m ∈ s) : ∀ᶠ i in U.f, P i m (y i) := by
      by_cases hq : ((m.2 : ℝ) : EReal) < low; swap
      · exact .of_forall fun _ h => (hq h).elim
      filter_upwards [hy, ht.eventually (lt_mem_nhds hq)] with i h1 h2 _
      refine le_trans (le_trans (le_of_lt h2) (h1 (z i))) ?_
      dsimp only [fee,u]
      apply add_le_add le_rfl
      rw [EReal.coe_le_coe_iff]
      gcongr
      · exact rdist_nonneg ..
      · exact Finset.le_sup (f := Prod.fst) hm
    exact ((eventually_all_finite s.finite_toSet).mpr each).mono fun i hi => ⟨_,hi⟩
  obtain ⟨p,ple,hp⟩ := h.upper (u y)
  simp only [EReal.coe_one, one_mul] at hp
  have le (k : ℕ) : low ≤ p + ↑(-(k * rdist (g (u x)) (g (u y)))) := by
    by_contra! h
    obtain ⟨q,h1,h2⟩ := EReal.exists_rat_btwn_of_lt h
    exact h1.not_ge <| ge_of_tendsto (cont hp k) ((hy (k,q)).mono fun i hi => hi h2)
  have h0 : low ≤ p := by simpa using le 0
  have hp' := EReal.coe_toReal ((ple.trans_lt (lt_top_iff_ne_top.mpr (he _))).ne)
    (bot_lt_iff_ne_bot.mp (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hv) h0))
  have hl : (low.toReal : EReal) = low := EReal.coe_toReal (he _) hv
  have hg : g (u y) = g (u x) := by
    symm
    rw [← rdist_eq_zero]
    by_contra h
    have pos := (rdist_nonneg _ _).lt_of_ne (Ne.symm h)
    obtain ⟨k,hk⟩ := exists_nat_gt ((p.toReal - low.toReal) / rdist (g (u x)) (g (u y)))
    have hh := le k
    rw [← hp', ← hl, ← EReal.coe_add, EReal.coe_le_coe_iff] at hh
    linarith only [hh, (div_lt_iff₀ pos).mp hk]
  refine ⟨y, (g.afterOne t).hull.emb_injective hg, ?_⟩
  change Tendsto _ _ (𝓝 low)
  rw [hg] at ple
  rw [h0.antisymm ple]
  exact hp.congr' (cost.mono fun i hi => hi _)

end OAI.NumberTheory.Langlands.RankLimit
