module

public import OAI.NumberTheory.ShaFiniteness.Arch.Surcharge
public import OAI.NumberTheory.ShaFiniteness.Direct.WarpAPI
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw

/-!
# Charging a step

The offsets charge `σ * -pair x (b.flag s)` in the limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj MeasureTheory Filter Topology

lemma spread_restr {L : Type*} [RankLat L] [FlagTheory] (b : L) (x : F L) :
    spread (fun U => len (b ⊓ U)) x = len (restr b x) := by
  rw [← spread_len]
  simp only [spread, layer, cut_restr, inf_top_eq]
  rfl

section
variable {X : Type*} [Flags X] [CutTheory X] {x y : X} {f : OAI.NumberTheory.HeckeWeil.AR.Obj X → ℝ}

lemma Simple.spread_le_of_le (hx : Simple x) (hy : Simple y) (hf : f ⊥ = 0)
    {a b c : ℝ} (hab : a ≤ b) (cx : InCap a b x) (cy : InCap a b y)
    (hle : ∀ r, f (cut x r) ≤ f (cut y r) + c) :
    spread f x - spread f y ≤ (b - a) * c := by
  rw [hx.spread_eq hf cx, hy.spread_eq hf cy, add_sub_add_left_eq_sub,
    ← integral_sub (hx.integrableOn _) (hy.integrableOn _)]
  refine (integral_mono ((hx.integrableOn _).sub (hy.integrableOn _))
    (integrable_const c) (fun r => sub_le_iff_le_add'.mpr (hle r))).trans ?_
  simp [Real.volume_real_Ioc, hab]

lemma Simple.tendsto_spread [ScoreTheory X] (hx : Simple x)
    {ι : Type*} {F : ι → OAI.NumberTheory.HeckeWeil.AR.Obj X → ℝ} {l : Filter ι}
    (hF : ∀ i, F i ⊥ = 0) (hf : f ⊥ = 0)
    (ht : Tendsto (fun i => F i ⊤) l (𝓝 (f ⊤)))
    (h : ∀ r, Tendsto (fun i => F i (cut x r)) l (𝓝 (f (cut x r)))) :
    Tendsto (fun i => spread (F i) x) l (𝓝 (spread f x)) := by
  obtain ⟨g,hg⟩ := hx.levels
  simp_rw [hg.spread_eq (hF _), hg.spread_eq hf]
  exact (ht.const_mul _).add (tendsto_finsetSum _ fun _ _ => (h _).const_mul _)

end

namespace Tape

variable {D : Script} {S : Square D} (t : Tape S) [t.Valid]
    {ι : Type} [Fintype ι] (b : D.S ⟶ᵢ fixed ι)
    {s : ι → ℝ} {σ e : ℝ}

private lemma tendsto_surcharge_block {i} (hi : σ * s i ≤ e)
    {X} (hx : t.Small X) (hb : X ≤ (t.blocks b).block i) :
    Tendsto (fun r => t.surcharge b r (r+e) (fun j => r + σ * s j) X)
      atTop (𝓝 (t.ht X + -(σ * s i) * len X)) := by
  have h := ((t.sec_growth [] hx).comp
    (tendsto_atTop_add_const_right _ (σ * s i) tendsto_id)).neg
  simp only [t.sec_nil, Function.comp_def, t.deg_nil, neg_neg, id_eq] at h
  refine (h.add_const _).congr (fun r => ?_)
  rw [t.surcharge_block b r hb (by simpa)]
  ring

variable [FlagTheory.{1}] {x : F t.Cut}

lemma tendsto_spread_surcharge (he : ∀ i, σ * s i ≤ e)
    (hx : SimpleOn {X | t.Small X} x) (fx : (t.blocks b).Fits x) :
    Tendsto (fun r => spread (t.surcharge b r (r+e) (fun j => r + σ * s j)) x)
      atTop (𝓝 (spread t.ht x - σ * pair x ((t.blocks b).flag s))) := by
  simp_rw [(t.surcharge_separates ..).spread_eq_sum hx fx,
    (t.ht_separates b).spread_eq_sum hx fx]
  rw [fx.pair_eq ((t.blocks b).fits_flag _), Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine tendsto_finsetSum _ fun i _ => ?_
  rw [Blocks.restr_flag, pair_anchor, ← mul_assoc, sub_eq_add_neg, ← neg_mul,
    ← spread_restr, ← spread_mul, ← hx.simple.spread_add (by simp; exact t.ht_bot) (by simp)]
  have h {X} (hX : t.Small X) :=
    t.tendsto_surcharge_block b (he i) ((t.cheap_block b i).small.inf hX) inf_le_left
  exact hx.simple.tendsto_spread (fun r => by rw [inf_bot_eq]; exact t.surcharge_bot ..)
    (by simp; exact t.ht_bot)
    (h t.small_top) (fun r => h (hx.mem r))

lemma spread_ht_step [LinearOrder ι] {f : D.R} {a c δ : ℝ}
    (hg : f.Good D.n) (hi : Function.Bijective (t.act f))
    (hs : ∀ i, σ * s i ≤ 0) (hδ : 0 ≤ δ)
    (hf : ∀ i j, let y := Op.block b i * f * Op.block b j
                 y ≠ 0 → y.cost D.n ≤ σ * (s i - s j) + δ)
    (hx : SimpleOn {X | t.Small X} x) (fx : (t.blocks b).Fits x)
    (ha : a ≤ c) (hcap : InCap a c ((t.blocks b).add x s)) :
    let z := (t.blocks b).step s (warp (t.act f)) x
    let R := (t.blocks b).flag s
    spread t.ht z ≤ spread t.ht x + σ * (pair z R - pair x R) + (c-a) * δ / 2 := by
  have hb := (t.ht_separates b).block_mem
  have hT (x : F t.Cut) (hx : SimpleOn {U : t.Cut | t.Small U} x) :
      SimpleOn {U : t.Cut | t.Small U} (warp (t.act f) x) :=
    hx.warp (f := t.act f) (by intro U h; exact t.small_map hg h)
  have hz := (t.blocks b).simpleOn_step t.basis_small hb s hT hx
  have hy := (t.blocks b).simpleOn_add t.basis_small hb hx s
  have he i := (hs i).trans hg.cost_nonneg

  intro z R
  suffices spread t.ht z - σ * pair z R ≤
    spread t.ht x - σ * pair x R + (c-a) * δ / 2 by linarith only [this]
  refine le_of_tendsto_of_tendsto'
    (t.tendsto_spread_surcharge b he hz (Blocks.fits_step _ _ _ _))
    ((t.tendsto_spread_surcharge b he hx fx).add_const _) fun r => ?_
  refine ((t.surcharge_separates ..).spread_step_le hx fx (hT _ hy)).trans ?_
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (hT _ hy).simple.spread_le_of_le hy.simple (t.surcharge_bot ..) ha
    (hcap.warp _) hcap fun u => ?_
  rw [cut_warp hi]
  have hw i : r + σ * s i ≤ r := by simpa using hs i
  have hv : r ≤ r + f.cost D.n := by simpa using hg.cost_nonneg
  refine le_trans ?_ (t.surcharge_diff b r hw hv hδ (hy.mem u) (Blocks.fits_add ..))
  refine t.surcharge_map b r hg hi.1 (fun i => (sub_le_self _ hδ).trans (hw i))
    (fun i => (hw i).trans hv) le_rfl ?_ _
  intro i j y hy
  linarith only [hf i j hy]

end Tape
end OAI.NumberTheory.ShaFiniteness
