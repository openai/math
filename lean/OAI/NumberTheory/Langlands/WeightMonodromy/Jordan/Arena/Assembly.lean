module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena.Sail
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity
import OAI.NumberTheory.Langlands.Grading.Copies
import OAI.NumberTheory.Langlands.GradeSplit
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena.Launch
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena.Steps

/-!
# Two-scale Jordan: crossings

Shared basket views; horizontal grading.

-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena

open scoped Ac
open BiproData

variable {C : Ac} [Abel C]

namespace Fleet

variable [Measured C] {s b : Board} {link : Link s b} (F : Fleet C link)
    {A B : C} {α β : Type} {n : ℕ}

theorem lane {G : Grading A B (Fin (n + 1))} {r} {I J : Zone}
    {f : Mor (I.atW F.X) A} {g : Mor (J.atW F.X) B}
    (big : Lane G r F.X I J f g) (sub : J.Sub I) (i : F.Strip) :
    Lane G r (F.Y i) I J ((F.strips I).incl i ≫ₐ f) ((F.strips J).incl i ≫ₐ g) := by
  intro x y h
  rw [Mor.seq_apply, Mor.seq_apply]
  exact big (F.natural sub i h)

variable (K : α → Zone) (P : On (fun a => (K a).atW F.X) A) (e : β ≃ α × F.Strip)

/-- Strip basket. -/
def view : On (fun z => (K (e z).1).atW (F.Y (e z).2)) A :=
  (P.flattenProd (fun a => F.strips (K a))).reindex e

variable [Fintype α] [Fintype β] {ε : ℝ}

def sweepSplit : Split A F.Strip :=
  P.mix fun a => (F.strips (K a)).split

def horiz : Move A A where
  ι := F.Strip
  gr := (F.sweepSplit K P).grading

private theorem cut (a i) {x} (hx : x ∈ (F.strips (K a)).split.part (Set.Iic i)) :
    (F.horiz K P).gr.cut i (P.incl a x)
      (((F.strips (K a)).incl i ≫ₐ P.incl a) ((F.strips (K a)).proj i x)) := by
  let S c := (F.strips (K c)).split
  change (P.mix S).cut _ _ _
  rw [Split.cut_rel, P.part_mix]
  refine ⟨P.incl_le_collect _ a ⟨_, hx, rfl⟩, ?_⟩
  rw [← Mor.seq_apply, P.proj_mix, P.incl_map, show S a = _ from rfl]
  rw [(F.strips (K a)).split_singleton, Mor.seq_assoc, Mor.seq_apply]

omit [Fintype β] in
private theorem cut_self (z) (y) :
    (F.horiz K P).gr.cut (e z).2 ((F.view K P e).incl z y) ((F.view K P e).incl z y) := by
  let a := (e z).1
  let i := (e z).2
  let Q := F.strips (K a)
  have hb : Q.incl i y ∈ Q.split.block i := by
    rw [Q.block_split]; exact ⟨_, rfl⟩
  have h := F.cut K P a i (Q.split.block_le_part Set.self_mem_Iic hb)
  rw [← Mor.seq_apply (Q.incl i) (Q.proj i), Q.diag, Mor.aid_apply, ← Mor.seq_apply] at h
  exact h

theorem horiz_self (e0 : 0 ≤ ε) :
    let D := finalBook (fun z => F.small (e z).2) _ (F.view K P e) e0
    (F.horiz K P).OnLates D D := by
  intro _ h l
  let M := atlas (fun z => F.small (e z).2) _ (F.view K P e) h l
  let G := (F.horiz K P).gr
  change G.Copies (len C) M M _
  refine Grading.Copies.of_image (δ := 0) ?_ (by unfold M; rw [atlas_zero]; simpa)
  intro T ht
  rw [← zero_mul (len C A)]
  refine (F.view K P e).codim_le_mul T (fun z => ?_)
  let S := (F.small (e z).2).orbit (K (e z).1) h l
  have eq : ((F.view K P e).incl z).pull T = ⊤ := by
    apply top_unique
    rw [← S.part_univ]
    refine S.part_le _ (fun o _ y hy => ?_)
    have hr : (F.view K P e).incl z y ∈ M.image o :=
      incl_atlas (fun z => F.small (e z).2) _ (F.view K P e) h l z o ⟨_, hy, rfl⟩
    exact ht o ⟨G.le_grSub _ _ ⟨_, hr, F.cut_self K P e z y⟩, hr⟩
  rw [eq, Length.sb_top, sub_self, zero_mul]

theorem horizontal (fine : ∀ a, (K a).size ≤ F.tiny) (budget : 1000 * F.p.γ * len C A ≤ ε)
    (h h') (l : b.Late h) (l' : s.Late h') (f) (m : link.MatchLate h h' f) :
    (F.horiz K P).gr.Copies (len C) ((atlas (fun _ => F.big) K P h l).map f)
      (atlas (fun z => F.small (e z).2) _ (F.view K P e) h' l') ε := by
  refine Grading.Copies.of_image (δ := F.p.γ * len C A) ?_ ?_
  · intro T ht
    refine (F.view K P e).codim_le_mul T (fun z => ?_)
    let a := (e z).1
    let i := (e z).2
    apply F.cross _ (fine a) h h' l l' f m i
    rintro o _ ⟨⟨x, ⟨hx, hx'⟩, rfl⟩, hy⟩
    refine ht (f o) ⟨(F.horiz K P).gr.le_grSub _ i ⟨_, ?_, F.cut K P a i hx'⟩,
      incl_atlas (fun z => F.small (e z).2) _ (F.view K P e) _ l' z _ ⟨_, hy, rfl⟩⟩
    exact Layout.image_le_map _ _ _ (incl_atlas (fun _ => F.big) K P h l a o ⟨_, hx, rfl⟩)
  · rw [Layout.defect_map, atlas_zero, atlas_zero]
    linarith [mul_nonneg F.p.nonneg ((len C).nonneg A)]

variable (P₀ : On (fun _ : α => F.full.atW F.X) A)

theorem common (budget : 1000 * F.p.γ * len C A ≤ ε)
    (l l') (f) (m : link.MatchLow l l' f) :
    (P₀.assemble (fun _ => F.big.start.low l)).Refines (len C)
      ((F.view (fun _ => F.full) P₀ e).assemble (fun z => (F.small (e z).2).start.low l')) f ε := by
  refine Layout.Aligns.of_image (δ := 2 * F.p.γ * len C A) ?_ ?_
  · intro T ht
    refine P₀.codim_le_mul T (fun a => F.low l l' f m _ (fun v => ?_))
    rw [← Mor.push_le_iff]
    refine le_trans (le_inf ?_ ?_) (ht (f v))
    · refine (Mor.push_mono _ inf_le_left).trans (le_trans ?_ (Layout.image_le_map _ _ _))
      rw [P₀.image_assemble, Mor.push_le_iff, P₀.pull_collect]
    · let Q := P₀.flattenProd (fun _ => F.strips F.full)
      let d i := ((F.small i).start.low l').image (f v)
      refine (Mor.push_mono _ inf_le_right).trans ?_
      rw [On.image_assemble, Mor.push_le_iff, On.collect_le]
      intro i
      rw [← Mor.seq_pull]
      change d i ≤ (Q.incl (a, i)).pull ((Q.reindex e).collect (fun z => d (e z).2))
      rw [Q.collect_reindex e (fun w => d w.2), Q.pull_collect]
  · rw [Layout.defect_map, P₀.defect_assemble, On.defect_assemble]
    have db := Finset.sum_le_sum
      (fun (a : α) (_ : a ∈ Finset.univ) => F.big.start.defect_low l)
    have ds := Finset.sum_le_sum
      (fun (z : β) (_ : z ∈ Finset.univ) => (F.small (e z).2).start.defect_low l')
    rw [← Finset.mul_sum, ← P₀.length_eq] at db
    rw [← Finset.mul_sum, ← (F.view (fun _ => F.full) P₀ e).length_eq] at ds
    linarith [mul_nonneg F.p.nonneg ((len C).nonneg A),
      mul_le_mul_of_nonneg_right F.order ((len C).nonneg A)]

end Fleet
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena

/-!
## Assembly of the two-scale Jordan grading

-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena

open scoped Ac
open BiproData

variable {C : Ac} [Abel C]

/-! Normalization of lengths and budgets. -/

structure Norm (r ℓ : Length C ℝ) (M : ℝ) : Prop where
  pos : 0 < M
  law (X) : ℓ X = M⁻¹ * r X

namespace Norm

variable {X Y : C} {r ℓ : Length C ℝ} {M ε : ℝ} (h : Norm r ℓ M) {κ : Type} {b : Board}

include h

theorem one (hX : r X = M) : ℓ X = 1 := by rw [h.law, hX, inv_mul_cancel₀ h.pos.ne']

theorem le {u v : ℝ} (a : u ≤ ε * M) (e : v = M⁻¹ * u) : v ≤ ε := by
  rw [e]
  exact (inv_mul_le_iff₀ h.pos).mpr (by rwa [mul_comm])

theorem defect {R : RelA X Y} (a : R.defect r ≤ ε * M) : R.defect ℓ ≤ ε := by
  refine h.le a ?_
  simp only [RelA.defect, RelA.rank, Length.sb, h.law]
  ring

theorem dist {R S : RelA X Y} (a : R.dist₁ r S ≤ ε * M) : R.dist₁ ℓ S ≤ ε := by
  refine h.le a ?_
  simp only [RelA.dist₁, Length.sbDist, Length.sb, h.law, mul_sub]

theorem align {L L' : Layout X κ} (a : L.Aligns r L' (ε * M)) : L.Aligns ℓ L' ε := by
  obtain ⟨_, w, d, l, u⟩ := a
  exact ⟨_, w, h.defect d, h.dist l, h.dist u⟩

theorem copy {g : Move X Y} {L : Layout X κ} {L' : Layout Y κ}
    (a : g.gr.Copies r L L' (ε * M)) : g.gr.Copies ℓ L L' ε := by
  obtain ⟨_, _, _, _, _, _, w, d, l, u⟩ := a
  exact ⟨_, _, _, _, _, _, w, h.defect d, h.align l, h.align u⟩

def highs (a : Highs r X b (ε * M)) : Highs ℓ X b ε :=
  ⟨a.high, fun k => h.defect (a.defect k)⟩

def lates (a : Lates r X b (ε * M)) : Lates ℓ X b ε :=
  ⟨a.orbit, fun k l => h.defect (a.defect k l)⟩

def scene (a : Scene r X b (ε * M)) : Scene ℓ X b ε where
  toHighs := h.highs a.toHighs
  low := a.low
  edge := a.edge
  defect_low k := h.defect (a.defect_low k)
  defect_edge l k := h.defect (a.defect_edge l k)
  left l k := h.align (a.left l k)
  right l k := h.align (a.right l k)

variable {g : Move X Y}

theorem onHighs {a : Highs r X b (ε * M)} {a' : Highs r Y b (ε * M)}
    (m : g.OnHighs a a') : g.OnHighs (h.highs a) (h.highs a') :=
  fun k => h.copy (m k)

theorem onLates {a : Lates r X b (ε * M)} {a' : Lates r Y b (ε * M)}
    (m : g.OnLates a a') : g.OnLates (h.lates a) (h.lates a') :=
  fun k l => h.copy (m k l)

theorem matchedHigh {a : Highs r X b (ε * M)} (m : a.Matched) : (h.highs a).Matched :=
  fun k k' c c' f t => h.align (m k k' c c' f t)

theorem matchedLate {a : Lates r X b (ε * M)} (m : a.Matched) : (h.lates a).Matched :=
  fun k k' l l' f t => h.align (m k k' l l' f t)

end Norm

/-- Last vertical refinement. -/
theorem grid {α : Type} [Fintype α] (K : α → Zone) {t : ℝ} (ht : 0 < t) :
    ∃ n, ∃ g : ∀ a, Grid (K a) n, ∀ a i, ((g a).layer i).size ≤ t := by
  let D := ∑ a, (K a).size
  have hD a : (K a).size ≤ D :=
    Finset.single_le_sum (f := fun a => (K a).size) (fun a _ => (K a).size_nonneg) (Finset.mem_univ a)
  obtain ⟨n, hn⟩ := exists_nat_gt (D / t)
  have hpos : (0 : ℝ) < n + 1 := by positivity
  let u a := (K a).size / (n + 1 : ℝ)
  have lim a : u a ≤ t := by
    refine (div_le_iff₀ hpos).mpr (le_trans (hD a) ?_)
    linarith [(div_lt_iff₀ ht).mp hn]
  let g a : Grid (K a) n := {
    pt i := (K a).lo + u a * i.val
    start := by simp
    finish := by simp [u, div_mul_cancel₀ _ hpos.ne', Zone.size]
    mono := fun i j hij => add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij)
      (div_nonneg (K a).size_nonneg hpos.le))
  }
  refine ⟨n, g, fun a i => ?_⟩
  simp only [g, Zone.size, Grid.layer, Fin.val_succ, Fin.val_castSucc]
  push_cast
  linarith [lim a]

/-- Advance the equivalence of strip indices. -/
def next {α β ι : Type} (e : β ≃ α × ι) (σ : Type) :
    σ × β ≃ (σ × α) × ι :=
  (Equiv.prodCongr (Equiv.refl σ) e).trans (Equiv.prodAssoc σ α ι).symm

variable [Measured C] {s b : Board} {link : Link s b} (F : Fleet C link)

theorem finish {A : C} {α β : Type} [Fintype α] [Fintype β]
    (K : α → Zone) (P : On (fun a => (K a).atW F.X) A) (e : β ≃ α × F.Strip)
    {ε η : ℝ} (se : 0 ≤ ε) (be : 0 ≤ η)
    (sb : 1000 * F.p.γ * len C A ≤ ε) (bb : 1000 * F.q.γ * len C A ≤ η)
    {sa : Lates (len C) A s ε} {ba : Lates (len C) A b η}
    (sl : Landed (fun z => F.small (e z).2) _ (F.view K P e) sa)
    (bl : Landed (fun _ => F.big) K P ba) :
    ∃ B, ∃ (g : Move A B) (gh : Move B B), ∃ ds db,
      g.OnLates sa ds ∧ g.OnLates ba db ∧ ds.Matched ∧ db.Matched ∧ gh.OnLates ds ds ∧
      ∀ h h' (l : b.Late h) (l' : s.Late h') f, link.MatchLate h h' f →
        gh.gr.Copies (len C) ((db.orbit h l).map f) (ds.orbit h' l') ε := by
  obtain ⟨n, g, fine⟩ := grid K F.tiny_pos
  obtain ⟨B, Q, G, lane⟩ := Vertical.exists_vertical P g (fun _ => F.big.law.toExact)
  let J (c : Fin (n + 1) × α) := (g c.2).layer c.1
  let d := next e (Fin (n + 1))
  rw [← G.len_eq] at sb bb
  refine ⟨B, move G, F.horiz J Q,
    finalBook (fun z => F.small (d z).2) _ (F.view J Q d) se,
    finalBook (fun _ => F.big) J Q be, ?_, ?_,
    final_match _ _ _ _ sb (fun _ => fine ..),
    final_match _ _ _ _ bb (fun _ => fine ..),
    F.horiz_self J Q d se, F.horizontal J Q d (fun _ => fine ..) sb⟩
  · exact continue_down _ _ _ sa sl se G (fun z => J (d z).1)
      (fun i z => (g (e z).1).sub i) (F.view J Q d)
      (fun i z => F.lane (lane i _) ((g (e z).1).sub i) (e z).2)
  · exact continue_down _ _ _ ba bl be G J (fun i a => (g a).sub i) Q lane

public theorem assembly : Assembly := by
  intro C _ _ s b link F ε η sfee bfee
  obtain ⟨n, m, t, timing⟩ := F.time
  let I := Fin F.p.N
  let J := Fin F.q.N
  let e : ((J × F.Strip) × I) ≃ (I × J) × F.Strip :=
    (Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _).symm

  let P := On.canon (fun _ : I × J => F.full.atW F.X)
  let A := bipro (fun _ : I × J => F.full.atW F.X)
  let M := len C A
  have pos : 0 < M := by
    have : Nonempty (I × J) := ⟨⟨⟨0, F.p.N_pos⟩, ⟨0, F.q.N_pos⟩⟩⟩
    change 0 < len C A
    rw [P.length_eq]
    exact Finset.sum_pos (fun _ _ => F.mass_pos) Finset.univ_nonempty
  refine ⟨M, pos, fun ℓ law => ?_⟩
  have sb : 1000 * F.p.γ * M ≤ ε * M := mul_le_mul_of_nonneg_right sfee pos.le
  have bb : 1000 * F.q.γ * M ≤ η * M := mul_le_mul_of_nonneg_right bfee pos.le
  have se : 0 ≤ ε * M :=
    (mul_nonneg (mul_nonneg (by norm_num) F.p.nonneg) pos.le).trans sb
  have be : 0 ≤ η * M :=
    (mul_nonneg (mul_nonneg (by norm_num) F.q.nonneg) pos.le).trans bb

  -- Initial arena with both basket views.
  obtain ⟨s0, low_s, fly_s⟩ := launch (fun z : J × F.Strip => F.small z.2)
    (F.view (fun _ => F.full) P e) _ sb
  obtain ⟨b0, low_b, fly_b⟩ := launch (fun _ => F.big) P _ bb
  have common l l' f (h : link.MatchLow l l' f) :
      (b0.low l).Refines (len C) (s0.low l') f (ε * M) := by
    rw [low_b, low_s]
    exact F.common e P sb l l' f h

  -- Small offset grading. Reindex large lanes to keep their column last.
  let R := Fin (n + 1)
  obtain ⟨A1, Q, G1, lane1⟩ := Vertical.exists_vertical (K := fun _ => F.full)
    P (fun a => t.grid a.1) (fun _ => F.big.law.toExact)
  have len1 : len C A1 = M := G1.len_eq _
  let K1 (a : R × I) := (t.grid a.2).layer a.1
  let K1' (a : (R × I) × J) := K1 a.1
  let P1 := Q.reindex (Equiv.prodAssoc R I J)
  let e1 := (next e R).trans (Equiv.prodCongr (Equiv.prodAssoc R I J).symm (Equiv.refl _))
  obtain ⟨s1, cs1, ms1, ls1⟩ := descend _ _ _ _ (fly_s.mono (by norm_num))
    G1 sb (fun _ => t) (F.view K1' P1 e1)
    (fun r z i => F.lane (lane1 r (i, z.1)) ((t.grid i).sub r) z.2)
  obtain ⟨b1, cb1, fly1⟩ := through _ _ _ _ fly_b G1 bb K1 (fun r i => (t.grid i).sub r)
    (fun a => (timing a.2 a.1).1) P1 (fun r i j => lane1 r (i, j))

  -- Large offset grading.
  let t2 (a : R × I) : Tide F.q (K1 a) m := (timing a.2 a.1).2.some
  let g2 (a : (R × I) × J) := (t2 a.1).grid a.2
  let K2 := lower K1 t2
  let e2 := next e1 (Fin (m + 1))
  obtain ⟨A2, P2, G2, lane2⟩ := Vertical.exists_vertical (K := K1') P1 g2
    (fun _ => F.big.law.toExact)
  have len2 : len C A2 = M := (G2.len_eq _).trans len1
  obtain ⟨b2, cb2, mb2, lb2⟩ := descend _ _ _ _ fly1 G2 (by rw [len1]; exact bb)
    t2 P2 (fun i a j => lane2 i (a, j))
  let small z := F.small (e2 z).2
  let s2 := finalBook small _ (F.view K2 P2 e2) se
  have cs2 : (move G2).OnLates s1.lates s2 :=
    continue_down _ _ _ _ ls1 se G2 (fun z => K2 (e2 z).1)
      (fun i z => (g2 (e1 z).1).sub i) (F.view K2 P2 e2)
      (fun i z => F.lane (lane2 i _) ((g2 (e1 z).1).sub i) (e1 z).2)

  obtain ⟨A3, g3, gh, s3, b3, cs3, cb3, ms3, mb3, csh, cross⟩ :=
    finish F K2 P2 e2 se be (by rw [len2]; exact sb) (by rw [len2]; exact bb)
      (final_landed small _ (F.view K2 P2 e2) se) lb2

  have h : Norm (len C) ℓ M := ⟨pos, law⟩
  exact ⟨{
    X0 := A
    X1 := A1
    X2 := A2
    X3 := A3
    g1 := move G1
    g2 := move G2
    g3 := g3
    gh := gh
    len0 := h.one rfl
    len1 := h.one len1
    len2 := h.one len2
    len3 := h.one ((g3.gr.len_eq _).trans len2)
    s0 := h.scene s0
    s1 := h.highs s1
    s2 := h.lates s2
    s3 := h.lates s3
    copy_s1 := h.onHighs cs1
    match_s1 := h.matchedHigh ms1
    copy_s2 := h.onLates cs2
    copy_s3 := h.onLates cs3
    match_s3 := h.matchedLate ms3
    copy_sh := h.onLates csh
    b0 := h.scene b0
    b1 := h.highs b1
    b2 := h.highs b2
    b3 := h.lates b3
    copy_b1 := h.onHighs cb1
    copy_b2 := h.onHighs cb2
    match_b2 := h.matchedHigh mb2
    copy_b3 := h.onLates cb3
    match_b3 := h.matchedLate mb3
    common_low _ _ _ m := h.align (common _ _ _ m)
    horizontal _ _ _ _ _ m := h.copy (cross _ _ _ _ _ m)
  }⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena
