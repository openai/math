module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sieve
public import OAI.NumberTheory.Langlands.LatticeModifications.Cost
public import OAI.CategoryTheory.Langlands.ExactChain

/-!
# Mass of the assembly spanned by a subobject

The assembly mass formula restricts to every set of inputs `S`, even
for non-resolving kernels. This lets us measure ranks of differentials
on assembled objects by limits of geometric quantities on the raw cells,
without choosing presentations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open scoped Ac
open Filter Topology

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {V X : C} {M : Type*} [GeneralizedBooleanAlgebra M]
  {Ω : M} {K : M → Sb V} {μ : M → ℝ} {b : M → Mor V X}

def spread (b : M → Mor V X) (S : Sb V) : Sb X :=
  ⨆ a, (b a).push S

lemma Assembly.spread_top (h : Assembly Ω K μ b) :
    spread b ⊤ = ⊤ := by simpa [spread] using h.span

open scoped RankMetric in
lemma Assembly.tendsto_spread (h : Assembly Ω K μ b) (S : Sb V) :
    Tendsto (fun p : Finpartition Ω => ∑ i ∈ p.parts, gap S (K i))
      atBot (𝓝 (rk (spread b S))) := by
  let g : M → Mor S.obj X := fun a => S.incl ≫ₐ b a
  let L : M → Sb S.obj := fun _ => ⊥
  have hg : Contrib Ω L g := h.pre _ fun _ => by simp [L]
  have e : spread b S = ⨆ a, (g a).range := by simp [spread, g, Mor.range_seq]
  have hb (S : Sb V) (i) : gap S (b i).ker = rk ((b i).push S) := by
    rw [← Mor.pull_bot, ← Mor.gap_gc]
    simp [gap]
  have hc (p : Finpartition Ω) :
      rk (hg.leg p).range = ∑ i ∈ p.parts, gap S (b i).ker := by
    change (len C).rk _ = _
    rw [Stage.rk_eq]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [hg.send_leg_part hi, hb]
      change rk (g i).range = _
      simp [g, Mor.range_seq]
    · intro i hi
      refine ⟨projector b i, ?_, fun j hj hne => ?_⟩
      · rw [hg.send_leg_part hi]
        simp [g, h.seq_projector]
      · have hd : Disjoint i j := p.disjoint hi hj hne.symm
        rw [hg.send_leg_part hj]
        simp [g, h.seq_projector, hd.eq_bot, h.add.bot]
  have hleg : Tendsto (fun p : Finpartition Ω => ∑ i ∈ p.parts, gap S (b i).ker)
      atBot (𝓝 (rk (spread b S))) := by
    rw [e]; simp only [← hc]
    exact (continuous_rk.tendsto _).comp (hg.tendsto_leg fun _ _ _ => le_rfl)
  have hadd := hleg.add h.separate
  rw [add_zero] at hadd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hleg hadd
    (fun _ => Finset.sum_le_sum fun i _ => gap_anti_right (h.kill i) S) ?_
  intro p
  dsimp
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [show (len C).rk (b i) = gap ⊤ (b i).ker by rw [hb, Mor.push_top]; rfl]
  have hh : gap ⊤ (K i) ≤ μ i := (colength _).le.trans (h.bound i)
  rw [gap_eq, top_sup_eq] at hh
  rw [gap_eq, gap_eq, gap_eq, top_sup_eq]
  linarith only [hh, rk_mono (sup_le_sup (le_refl S) (h.kill i))]

lemma Assembly.cost (h : Assembly Ω K μ b) (S : Sb V) :
    maskCost Ω K S = rk (spread b S) :=
  (h.tendsto_spread S).limUnder_eq

omit [GeneralizedBooleanAlgebra M] in
lemma spread_natural {V' X' : C} {b' : M → Mor V' X'} {f : Mor V V'} {g : Mor X X'}
    (e : ∀ a, b a ≫ₐ g = f ≫ₐ b' a) (S : Sb V) :
    g.push (spread b S) = spread b' (f.push S) := by
  unfold spread
  rw [g.gc.l_iSup]
  exact iSup_congr fun a => by rw [← Mor.seq_push, e, Mor.seq_push]

omit [GeneralizedBooleanAlgebra M] in
lemma mono_spread : Monotone (spread b) :=
  fun _ _ h => iSup_mono fun _ => Mor.push_mono _ h

omit [GeneralizedBooleanAlgebra M] in
lemma spread_sup (S T : Sb V) :
    spread b (S ⊔ T) = spread b S ⊔ spread b T := by
  simp only [spread, Mor.push_sup, iSup_sup_eq]

lemma Saturates.congr {m r m' r' : ℕ → ℝ} (h : Saturates m r)
    (hm : ∀ i, m i = m' i) (hr : ∀ i, r i = r' i) : Saturates m' r' :=
  funext hm ▸ funext hr ▸ h

omit [LengthComplete C] in
lemma Saturates.exactOn {Y : ℕ → C} {S : ∀ i, Sb (Y i)} {g : ∀ i, Mor (Y i) (Y (i + 1))}
    (h : Saturates (fun i => rk (S i)) (fun i => rk ((g i).push (S i))))
    (hc : ∀ i, g i ≫ₐ g (i + 1) = 0)
    (hm : ∀ i, (g i).push (S i) ≤ S (i + 1)) : ExactOn g S := by
  have r (i) : rk ((g i).ker ⊓ S i) = rk (S i) - rk ((g i).push (S i)) := by
    rw [eq_sub_iff_add_eq, add_comm, inf_comm]
    exact (len C).sb_push_add ..
  constructor
  · refine (eq_of_le_of_rk_ge bot_le ?_).symm
    rw [Sb.rk_bot, r, sub_nonpos]
    exact h.zero
  intro i
  have hk := (g i).push_mono (show S i ≤ ⊤ from le_top)
  rw [Mor.push_top] at hk
  refine (eq_of_le_of_rk_ge (le_inf
    (hk.trans <| Mor.range_le_ker_iff.mpr (hc i)) (hm i)) ?_).symm
  rw [r, sub_le_iff_le_add]
  exact h.succ i

theorem Saturates.spread {X V : ℕ → C} {K : ∀ i, M → Sb (V i)}
    {μ : ℕ → M → ℝ} {b : ∀ i, M → Mor (V i) (X i)}
    {S : ∀ i, Sb (V i)} {g : ∀ i, Mor (X i) (X (i + 1))}
    {f : ∀ i, Mor (V i) (V (i + 1))}
    (h : Saturates (fun i => maskCost Ω (K i) (S i))
      (fun i => maskCost Ω (K (i + 1)) ((f i).push (S i))))
    (assm : ∀ i, Assembly Ω (K i) (μ i) (b i))
    (sq : ∀ i a, b i a ≫ₐ g i = f i ≫ₐ b (i + 1) a)
    (map : ∀ i, (f i).push (S i) ≤ S (i + 1))
    (complex : ∀ i, g i ≫ₐ g (i + 1) = 0) :
    ExactOn g (fun i => spread (b i) (S i)) := by
  refine Saturates.exactOn (h.congr (fun i => (assm i).cost _) ?_) complex ?_
  · intro i
    rw [(assm _).cost, spread_natural (sq i)]
  · intro i
    rw [spread_natural (sq i)]
    exact mono_spread (map i)


end OAI.NumberTheory.Langlands.LatticeModifications
