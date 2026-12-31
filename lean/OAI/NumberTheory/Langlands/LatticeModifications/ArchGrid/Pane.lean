module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
public import OAI.NumberTheory.Langlands.LatticeModifications.Mesh.Panorama
public import OAI.NumberTheory.Langlands.LatticeModifications.Backend
public import OAI.NumberTheory.Langlands.LatticeModifications.Faster
import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.ArchGridAsymptotic
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-!
# A panoramic window

The packed archimedean grids are strips as used for the lower panorama.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid

open Mesh Real Filter

variable (I : Type) [Fintype I] [DecidableEq I] (q : Gears) (x : Chip)

def kList (q : Gears) (μ : ℝ) : ℝ :=
  2 / (μ / √(2*π)) ^ q.g

theorem kList_pos {μ : ℝ} (hp : 0 < μ) : 0 < kList q μ := by unfold kList; positivity

variable {H : Type} [Group H] (C D : CubeChart H q.g)

/-- Physical-coordinate realization of a strip. -/
structure Mosaic (m : Micro) {n : I → ℕ} {X : Type} (L : Strip n q.g X) (s : X → H) :
    Prop where
  syncTile (i j) : L.tile i = L.tile j →
    ∃ a : H,
      (a * s i ∈ D.cube (spot m) ∧ coord q x m D (a * s i) = L.z i) ∧
      (a * s j ∈ D.cube (spot m) ∧ coord q x m D (a * s j) = L.z j)
  apart (i j) : L.tile i ≠ L.tile j →
    sep m ≤ ‖coord q x m D (s i) - coord q x m D (s j)‖

structure Pane (m : Micro) (ℓ μ δ : ℝ) : Prop where
  side : Wide x m ℓ
  low : LowOK q x m ℓ μ C D (sample q x m ℓ μ C D)
  size :
    Fintype.card (ListIdx q x m ℓ μ) ≤ kList q μ * factor q x m ℓ
  strip (n : I → ℕ) :
    ∃ L : Strip n q.g (ListIdx q x m ℓ μ × Index n),
      L.Good m μ ∧
      Mosaic I q x D m L (fun i => sample q x m ℓ μ C D i.1) ∧
      ∀ i, L.track i = i.2
  card (n : I → ℕ) (hn : ∀ k, n k ≤ m.M ^ 3) :
    Fintype.card (ListIdx q x m ℓ μ × Index n) ≤ exp (m.lg ^ 20)
  lower (n : I → ℕ) :
    (1 - δ) * factor q x m ℓ * oscFactor μ n ≤
      Fintype.card (ListIdx q x m ℓ μ × Index n) * Backend.alpha I q.g μ

section

variable {m : Micro} {ℓ μ δ : ℝ} (hp : 0 < μ) (n : I → ℕ)

include hp
omit [Fintype I] [DecidableEq I] in
private theorem weave_strip (low : LowOK q x m ℓ μ C D (sample q x m ℓ μ C D))
    (lb : 1 ≤ span m / 2) (ub : span m ≤ m.M ^ (0.301 : ℝ)) :
    ∃ L : Strip n q.g (ListIdx q x m ℓ μ × Index n),
      L.Good m μ ∧
      Mosaic I q x D m L (fun i => sample q x m ℓ μ C D i.1) ∧
      ∀ i, L.track i = i.2 := by
  let f := Fintype.equivFin (LowTile q x m ℓ)
  let L : Strip n q.g (ListIdx q x m ℓ μ × Index n) := {
    tile i := f i.1.1
    track := Prod.snd
    z i r := μ * centered (i.1.2 r)
    span := ((count m μ : ℝ)-1) * μ }
  have e i j (h : L.tile i = L.tile j) : i.1.1 = j.1.1 := f.injective (Fin.ext h)
  refine ⟨L,⟨?_,⟨lb.trans low.spanLower,low.spanUpper.trans ub⟩,?_,?_,?_⟩,⟨?_,?_⟩,fun _ => rfl⟩
  · intro i j h t hn
    obtain ⟨r,d⟩ := Function.ne_iff.mp
      (show i.1.2 ≠ j.1.2 from fun a => hn (Prod.ext (Prod.ext (e i j h) a) t))
    refine ⟨r,?_⟩
    dsimp only [L]
    rw [← mul_sub, abs_mul, abs_of_pos hp]
    exact le_mul_of_one_le_right hp.le (sep_centered d)
  · intro i r
    dsimp only [L]
    rw [abs_mul,abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_left (abs_centered (i.1.2 r)) hp.le]
  · intro i r
    refine ⟨((i.1.1,fun _ => 0),i.2),rfl,?_⟩
    simp only [L,centered,Fin.val_zero,Nat.cast_zero]
    ring
  · intro i r
    have pos := NeZero.pos (count m μ)
    refine ⟨((i.1.1,fun _ => ⟨count m μ - 1,by omega⟩),i.2),rfl,?_⟩
    simp only [L,centered,Nat.cast_sub pos,Nat.cast_one]
    ring
  · intro i j h
    obtain ⟨a,b⟩ := low.recenter
    refine ⟨_,b i.1,?_⟩
    rw [e i j h]
    exact b j.1
  · intro i j h
    exact low.separate i.1 j.1 (fun he => h (congrArg (fun t => (f t).val) he))

omit hp
private theorem osc :
    oscFactor μ n = (2 * μ^2)^Fintype.card I * Fintype.card (Index n) := by
  simp [oscFactor, Finset.prod_mul_distrib, Index, Fintype.card_pi]

private theorem card_index (hn : ∀ k, n k ≤ m.M ^ 3) :
    Fintype.card (Index n) ≤ (m.M ^ 3 + 1) ^ Fintype.card I := by
  simp only [Index,Fintype.card_pi,Fintype.card_fin,Nat.cast_prod,Nat.cast_add,Nat.cast_one]
  rw [← Finset.card_univ,← Finset.prod_const]
  gcongr
  apply hn

end

theorem pane_eventually
    {μ δ : ℝ} (hp : 0 < μ) (hd : 0 < δ)
    {J : Type} {U : UFrame J} {m : J → Micro} {ℓ : J → ℝ} (hm : BigMicro U m)
    (hl : ∀ᶠ i in U.f, Wide x (m i) (ℓ i))
    (lo : ∀ᶠ i in U.f, LowOK q x (m i) (ℓ i) μ C D
      (sample q x (m i) (ℓ i) μ C D)) :
    ∀ᶠ i in U.f, Pane I q x C D (m i) (ℓ i) μ δ := by
  have card : ∀ᶠ i in U.f,
      exp ((m i).lg^9) * ((m i).M ^ 3 + 1)^Fintype.card I ≤ exp ((m i).lg^20) := by
    growth [hm.scale]
  have span : ∀ᶠ i in U.f, 1 ≤ span (m i) / 2 ∧ span (m i) ≤ (m i).M ^ (0.301 : ℝ) := by
    apply Eventually.and <;> growth unfold [span] [hm.scale]
  have t := (list_count hm x hl q hp).eventually
    (Icc_mem_nhds (show 1-δ < 1 by linarith) (show (1:ℝ)<2 by norm_num))
  filter_upwards [hl,lo,list_bound hm x hl q hp,t,card,span]
    with i hl low b v card span
  have pos := factor_pos q x (m i) hl.pos
  refine ⟨hl,low,?_,fun n => weave_strip I q x C D hp n low span.1 span.2,?_,?_⟩
  · rw [kList,div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact (div_le_iff₀ pos).mp v.2
  · intro n hn
    rw [Fintype.card_prod,Nat.cast_mul]
    exact le_trans (mul_le_mul b (card_index I n hn) (by positivity) (by positivity)) card
  · intro n
    rw [osc,Fintype.card_prod,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ pos).mp v.1) (by positivity)).trans
      (by unfold Backend.alpha; apply le_of_eq; ring)

end OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
