module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Light
public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Graph
import OAI.NumberTheory.Langlands.RankAdapters
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.MixerBasic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Mixed erasure gives rank motion graphs

`mixer_graph`: a collection of sides, each with two partners with the
same partner observations for every side. Apply the nuisance lemma
and mixed erasure to give a `RankMotion.Graph`.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open RankMotion Finset

variable {L I Ω : Type*} [Lattice L] [BoundedOrder L] [Ranked L] [Fintype I]
variable {V : I → L} {m : I → ℝ}

private structure Param (δ T ε : ℝ) (L : Type*) [Lattice L] [BoundedOrder L] [Ranked L] :
    Prop where
  bot : rk (⊥ : L) = 0
  top : rk (⊤ : L) = T
  nonneg : 0 ≤ δ
  six : 6 * δ ≤ ε
  one : ε ≤ 1

namespace Param

variable {δ T ε : ℝ} (p : Param δ T ε L)
include p

private lemma ε_nonneg : 0 ≤ ε := by linarith only [p.nonneg, p.six]
private lemma half : δ ≤ 1 / 2 := by linarith only [p.one, p.six]
private lemma two : 2 * δ ≤ ε := by linarith only [p.nonneg, p.six]

private lemma gap_bot (x : L) : gap x ⊥ = rk x := by
  rw [gap, inf_bot_eq, p.bot, sub_zero]

private lemma gap_top (x : L) : gap ⊤ x = T - rk x := by
  rw [gap, top_inf_eq, p.top]

private lemma volume : vol L = T :=
  (p.gap_bot _).trans p.top

private lemma size : 0 ≤ T := by rw [← p.volume]; exact gap_nonneg ..

private lemma noise (h : Balanced rk V m (δ * T)) :
    LowNoise ε V univ := by
  have h' : Balanced (gap · ⊥) V m (δ * T) := by
    rw [funext p.gap_bot]
    exact h
  obtain ⟨n, hn, hs⟩ := h'.exists_noise
  refine ⟨n, hn.trans ?_, hs⟩
  rw [← mul_assoc, p.volume]
  exact mul_le_mul_of_nonneg_right p.six p.size

private lemma noise_map {K : Type*} {A : K → L} (f : I ↪ K)
    (h : Balanced rk (fun i => A (f i)) m (δ * T)) :
    LowNoise ε A (univ.map f) := by
  obtain ⟨n, hn, hs⟩ := p.noise h
  refine ⟨n, hn, ?_⟩
  rw [sum_map]; exact hs

variable {J J' : Type*} [Fintype J] [Fintype J']
variable {M : Mixer Ω (rk (α := L)) m (δ * T)} {s t : Set Ω}
variable {U : J → L} {U' : J' → L} {n : J → ℝ} {n' : J' → ℝ}
variable {E : I → J → L} {E' : I → J' → L}
variable {w : I → J → ℝ} {w' : I → J' → ℝ}

private lemma null (h : M.Pairing s V U n E w δ)
    {i : I} {j : J} (h0 : toProb (w i) j = 0) : E i j = ⊥ := by
  have hw : w i j = 0 := by
    by_contra hn
    exact ((h.light i).toProb_ne_zero p.half j).mpr hn h0
  refine eq_bot_iff.mpr (gap_nonpos.mp ?_)
  rw [p.gap_bot, ← hw]
  exact h.square.capped i j

private lemma partner {K : Type*} {A : K → L} {P : Partner L K J}
    (f : I ↪ K) (h : M.Pairing s (fun i => A (f i)) P.obs n
      (fun i => P.edge (f i)) w δ)
    (hp : ∀ i, P.share (f i) = toProb (w i)) :
    GoodPartner ε A P (univ.map f) where
  noise := p.noise h.square.right
  left k hk j := by
    obtain ⟨i, -, rfl⟩ := mem_map.mp hk
    exact h.square.le_left i j
  right k hk j := by
    obtain ⟨i, -, rfl⟩ := mem_map.mp hk
    exact h.square.le_right i j
  prob k hk j := by
    obtain ⟨i, -, rfl⟩ := mem_map.mp hk
    rw [hp i]
    exact ⟨(h.light i).toProb_nonneg p.half j,
      ((h.light i).toProb_le p.half j).trans p.two⟩
  cover k hk := by
    obtain ⟨i, -, rfl⟩ := mem_map.mp hk
    rw [hp i]
    exact (h.light i).sum_one p.half

private lemma erasure (h : M.Pairing s V U n E w δ) (h' : M.Pairing t V U' n' E' w' δ)
    (hd : Disjoint s t) (a : I → Finset J) (b : I → Finset J')
    (ha : ∀ i, 1 ≤ (a i).sum (toProb (w i)) + (b i).sum (toProb (w' i))) :
    gap ⊤ (univ.sup fun i => (a i).sup (E i) ⊔ (b i).sup (E' i)) ≤ ε * vol L := by
  have he := (abs_le.mp (h.mix.estimate_pair h'.mix hd a b)).1
  have hb := sum_le_sum fun i (_ : i ∈ univ) =>
    (h.light i).min_pair p.half (h'.light i) (ha i)
  rw [← mul_sum] at hb
  have hm : T - δ * T ≤ ∑ i, m i := by
    have ht := (abs_le.mp h.square.left.total).1
    rw [p.top] at ht
    linarith only [ht]
  have hc := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 1 - δ by linarith only [p.half])
  rw [p.gap_top, p.volume]
  have hcost : 3 * δ * T ≤ ε * T :=
    mul_le_mul_of_nonneg_right (by linarith only [p.six, p.nonneg]) p.size
  linarith only [he, hb, hc, hcost, mul_nonneg (sq_nonneg δ) p.size]

end Param

/-- A collection of sides yields a rank motion graph on the disjoint
union of their vertices. The partner observations (`U` for the main
partner, `U'` for the spare) are common across all sides. Also permits
using smaller observations `v`, assuming they still detect.

Graph loss `ε` can be taken to be six times the relative error `δ`
in the mixer and light-weight estimates. -/
public theorem mixer_graph
    {A J J' : Type} [Fintype A] [Nonempty A] [Fintype J] [Fintype J']
    {I : A → Type*} [∀ a, Fintype (I a)]
    {T δ ε b : ℝ} {v : (a : A) → I a → L} {w : (a : A) → I a → J → ℝ}
    (bot : rk (⊥ : L) = 0) (top : rk (⊤ : L) = T)
    (hd : 0 ≤ δ) (he : 6 * δ ≤ ε) (he' : ε ≤ 1)
    (hb : Fintype.card A ≤ b)
    {s t : Set Ω} (disj : Disjoint s t)
    (U : J → L) (U' : J' → L)
    (mix : ∀ a, ∃ (V : I a → L) (m : I a → ℝ) (M : Mixer Ω (rk (α := L)) m (δ * T)),
      (∀ i, v a i ≤ V i) ∧
      (T - rk (univ.sup (v a)) ≤ ε * T) ∧
      M.Pairs s V U (w a) δ ∧
      ∃ w', M.Pairs t V U' w' δ) :
    Graph ε b (fun i : Sigma I => v i.1 i.2) (fun i => toProb (w i.1 i.2)) := by
  classical
  have p : Param δ T ε L := ⟨bot, top, hd, he, he'⟩
  choose V m M inc det hmain spare using mix
  choose n E h using hmain
  choose w' n' E' h' using spare
  let f (a : A) : I a ↪ Sigma I := Function.Embedding.sigmaMk a
  let P : Partner L (Sigma I) J :=
    ⟨U, fun i => E i.1 i.2, fun i => toProb (w i.1 i.2)⟩
  let Q : Partner L (Sigma I) J' :=
    ⟨U', fun i => E' i.1 i.2, fun i => toProb (w' i.1 i.2)⟩
  have hb' : (1 : ℝ) ≤ Fintype.card A := by
    exact_mod_cast (Fintype.card_pos (α := A))
  refine ⟨⟨p.ε_nonneg, he'⟩, hb'.trans hb, fun i => V i.1 i.2, A, inferInstance,
    fun a => univ.map (f a), P, J', inferInstance, Q, inferInstance, hb, ?_, rfl, ?_, ?_⟩
  · rintro ⟨a, i⟩
    exact ⟨a, mem_map.mpr ⟨i, mem_univ i, rfl⟩⟩
  · rintro ⟨a, i⟩ j h0
    exact p.null (h a) h0
  intro a
  refine ⟨p.noise_map (f a) (h a).square.left, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨k, -, rfl⟩ := mem_map.mp hi
    exact inc a k
  · rw [sup_map, p.gap_top, p.volume]
    exact det a
  · exact p.partner (f a) (h a) (fun _ => rfl)
  · exact p.partner (f a) (h' a) (fun _ => rfl)
  · intro u u' hu
    rw [sup_map]
    refine p.erasure (h a) (h' a) disj (u ∘ f a) (u' ∘ f a) ?_
    intro i
    exact hu (f a i) (mem_map.mpr ⟨i, mem_univ i, rfl⟩)

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
