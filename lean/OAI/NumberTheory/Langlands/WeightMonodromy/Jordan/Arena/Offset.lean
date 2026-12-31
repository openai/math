module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena.Sail
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import OAI.NumberTheory.Langlands.Win.WinLaw

/-!
# Sweeping arena copies by offsets

Proof of spanning for the critical vertical grade. This is the heart of the offset
device. Each copy sees an endomorphism leg into the arena, by translating the active
slices. For an interior step of the copy, the leg sends the staircase to ordinary
grades in the respective output copies. Gusts generation modulo preceding staircase
therefore gives generation for most of the graded arena.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena

open scoped Ac
open BiproData

variable {C : Ac} [Abel C]

open Classical

variable {A B : C}

private theorem rel_sum (R : RelA A B) {ι : Type} {x : ι → El A} {y : ι → El B}
    (h : ∀ i, R (x i) (y i)) (s : Finset ι) :
    R (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact R.add (h i) ih

variable [Measured C] {p : Pace} {X : Win C} {I J : Zone} {n : ℕ}

namespace Wind

variable (W : Wind p X)

/-- Destination of one slice from a column; out of bounds or inactive → zero.
Polymorphic in supplying the columns. -/
def send (f : Fin p.N → Mor A B) (j : Fin p.N) (a : W.Idx) : Mor A B :=
  if h : a ∈ W.active ∧ j.val + W.jump a < p.N then f ⟨_, h.2⟩ else 0

/-- Shift from one input column. -/
def leg (I : Zone) (f : Fin p.N → Mor (I.atW X) A) (j : Fin p.N) : Mor (I.atW X) A :=
  ∑ a, (W.split I).proj {a} ≫ₐ W.send f j a

theorem send_eq (f : Fin p.N → Mor A B) {j k : Fin p.N} {a}
    (ha : a ∈ W.active) (e : j.val + W.jump a = k.val) :
    W.send f j a = f k := by
  rw [send, dite_eq_left ⟨ha, e.trans_lt k.isLt⟩]
  exact congrArg f (Fin.ext e)

theorem leg_apply (f : Fin p.N → Mor (I.atW X) A) (j) {a} {x}
    (hx : x ∈ (W.split I).block a) :
    W.leg I f j x = W.send f j a x := by
  rw [leg, Mor.sum_apply, Finset.sum_eq_single a]
  · rw [Mor.seq_apply, Split.proj_of_mem _ hx]
  · intro b _ hba
    rw [Mor.seq_apply, Split.proj_of_block_notMem _ _ hx]
    · simp
    · exact Ne.symm hba
  · simp

theorem leg_eq (c : W.Still) (f : Fin p.N → Mor (I.atW X) A) (j) :
    W.leg I f j = f j := by
  apply (W.split I).ext_mor_block
  intro a x hx
  rw [W.leg_apply f j hx, W.send_eq (k := j) f (by simp [c.1]) (by simp [c.2])]

theorem reach (k : Fin p.N) (h : p.stride ≤ k.val) (a) :
    ∃ j : Fin p.N, j.val + W.jump a = k.val :=
  ⟨⟨_, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩, Nat.sub_add_cancel ((W.jump_le a).trans h)⟩

/-- Shifted lanes still lanes when the interval is independent of column. -/
theorem lane_leg (G : Grading A B (Fin (n + 1))) (i) (s : J.Sub I)
    (f : Fin p.N → Mor (I.atW X) A) (g : Fin p.N → Mor (J.atW X) B)
    (lane : ∀ k, Lane G i X I J (f k) (g k)) (j) :
    Lane G i X I J (W.leg I f j) (W.leg J g j) := by
  intro x y h
  rw [leg, leg, Mor.sum_apply, Mor.sum_apply]
  refine rel_sum _ (fun a => ?_) _
  rw [Mor.seq_apply, Mor.seq_apply]
  simp only [send]
  split
  · exact lane _ (W.cut s {a} h)
  · simp

/-- Leg sends staircase to a cut condition. -/
private theorem slack_le
    (f : Fin p.N → Mor (I.atW X) A) (T : Sb A)
    (d : Fin p.N → ℝ)
    (hd : ∀ (j k : Fin p.N) a, j.val + W.jump a = k.val → d j + W.offset a = d k)
    (flat : ∀ k, I.through X (d k) ≤ (f k).pull T)
    (j) :
    W.slack I (d j) ≤ (W.leg I f j).pull T := by
  rw [slack, Split.mix_le_iff]
  rintro a x ⟨hx, block⟩
  rw [Mor.mem_pull, W.leg_apply _ _ block, send]
  split
  next h =>
    let k : Fin p.N := ⟨_, h.2⟩
    rw [ite_eq_left h.1, hd j k a rfl] at hx
    exact flat k hx
  · simp

end Wind

namespace Sail

variable {b : Board} {full : Zone} {tiny : ℝ} (s : Sail b p full tiny X)
variable {G : Grading A B (Fin (n + 1))} {i : Fin (n + 1)}
variable {t : Tide p I n} {f : Fin p.N → Mor (I.atW X) A}

/-- One row of the offset grading step. -/
structure Row (G : Grading A B (Fin (n + 1))) (i) (t : Tide p I n)
    (f : Fin p.N → Mor (I.atW X) A) where
  good : i ∉ t.rim
  col (k) : Mor (((t.grid k).layer i).atW X) B
  lane (k) : Lane G i X I ((t.grid k).layer i) (f k) (col k)

variable (r : Row G i t f)

include r in
theorem slack_hi (h) (j) :
    (s.wind h).slack I ((t.grid j).layer i).hi ≤
      ((s.wind h).leg I f j).pull (G.cut i).dom := by
  refine (s.wind h).slack_le f _ (fun j => ((t.grid j).layer i).hi)
    (fun u v _ e => (t.translate u v i r.good _ e).2) (fun k => ?_) j
  rw [← Zone.dom_cut]
  rintro x ⟨y, hxy⟩
  exact ⟨_, r.lane k hxy⟩

include r in
theorem slack_lo (h) (j) :
    (s.wind h).slack I ((t.grid j).layer i).lo ≤
      ((s.wind h).leg I f j).pull (G.cut i).ker := by
  refine (s.wind h).slack_le f _ (fun j => ((t.grid j).layer i).lo)
    (fun u v _ e => (t.translate u v i r.good _ e).1) (fun k => ?_) j
  rw [← Zone.ker_cut ((t.grid k).sub i) s.law.toExact]
  intro x hx
  have hy := r.lane k (x := x) (y := 0) hx
  simpa [RelA.mem_ker] using hy

/-- A gust generator in the vertical grade. -/
def seed (_r : Row G i t f) (h) (j : Fin p.N) (v : b.H h) : Sb B :=
  (G.cut i).push (((s.wind h).leg I f j).push (s.gust I ((t.grid j).layer i) h v))

theorem seed_le (h) (c : ¬ b.Late h) (j v) :
    s.seed r h j v ≤
      G.grSub (((s.wind h).leg I f j).push (s.slot I h v)) :=
  le_trans ((G.cut i).push_mono (Mor.push_mono _
    ((s.gust_le (t.good j i r.good) h c v).trans inf_le_left))) (G.le_grSub ..)

private theorem seed_iff (h) (c : ¬ b.Late h) (j v) (T : Sb B) :
    s.seed r h j v ≤ T ↔
      s.gust I ((t.grid j).layer i) h v ≤
        ((s.wind h).leg I f j).pull ((G.cut i).pull T) := by
  constructor
  · intro H x hx
    obtain ⟨y, hy⟩ := s.slack_hi r h j (s.gust_le (t.good j i r.good) h c v hx).2
    exact ⟨y, H ⟨_, ⟨x, hx, rfl⟩, hy⟩, hy⟩
  · rintro H y ⟨_, ⟨x, hx, rfl⟩, hy⟩
    obtain ⟨z, hz, hxz⟩ := H hx
    rwa [RelA.eq_of_mulVal_bot _ (G.mulVal i) hy hxz]

include r in
private theorem slack_pull (h) (j) (T : Sb B) :
    (s.wind h).slack I ((t.grid j).layer i).lo ≤
      ((s.wind h).leg I f j).pull ((G.cut i).pull T) :=
  fun _ hx => ⟨0, T.zero_mem, s.slack_lo r h j hx⟩

/-- Matching of seeds. -/
theorem seed_match (h h') (c : ¬ b.Late h) (c' : ¬ b.Late h') (g) (m : b.Match h h' g)
    (j v) (T : Sb B)
    (H : ∀ v', b.orb h' v' = g (b.orb h v) → s.seed r h' j v' ≤ T) :
    s.seed r h j v ≤ T := by
  rw [s.seed_iff r h c]
  refine s.gust_match (t.good j i r.good) h h' c c' g m v _ (s.slack_pull r _ _ _) ?_
  intro v' e
  rw [s.same h h' c c' g m]
  exact (s.seed_iff r h' c' ..).mp (H _ e)

private theorem active_cover (h) (c : ¬ b.Late h) (T : Sb B)
    (H : ∀ j v, s.seed r h j v ≤ T) (k : Fin p.N) (core : p.stride ≤ k.val) :
    let J := (t.grid k).layer i
    let W := s.wind h
    ∀ a ∈ W.active, (W.split I).block a ⊓ I.through X (J.hi - p.γ * J.size) ≤
      (f k).pull ((G.cut i).pull T) := by
  intro J W a ha x hx
  obtain ⟨j, e⟩ := W.reach k core a
  have hcov := s.cover (t.good j i r.good) h c _ (s.slack_pull r h j T)
    (fun v => (s.seed_iff r h c j v T).mp (H j v)) a ha
  obtain ⟨elo, ehi⟩ := t.translate j k i r.good _ e
  have es : ((t.grid j).layer i).size = ((t.grid k).layer i).size := by
    rw [Zone.size, Zone.size, ← elo, ← ehi]; ring
  rw [Wind.offset, ehi, es] at hcov
  have hz := hcov hx
  rwa [Mor.mem_pull, (s.wind h).leg_apply f j hx.1, (s.wind h).send_eq f ha e] at hz

private theorem codim_aux {D : C} (U V T : Sb D) (h : U ⊓ V ≤ T) (a : ℝ)
    (hv : len C D - (len C).sb U ≤ a) (hw : len C D - (len C).sb V ≤ a) :
    len C D - (len C).sb T ≤ a + a := by
  linarith [(len C).modular U V, (len C).sb_mono h, (len C).sb_le (U ⊔ V)]

/-- Most of the target column is covered, jointly over seeds of the input columns. -/
theorem seed_codim (h) (c : ¬ b.Late h) (T : Sb B) (H : ∀ j v, s.seed r h j v ≤ T)
    (k : Fin p.N) (core : p.stride ≤ k.val) :
    let J := (t.grid k).layer i
    len C (J.atW X) - (len C).sb ((r.col k).pull T) ≤ 2 * p.γ * len C (J.atW X) := by
  intro J
  let W := s.wind h
  let d := J.hi - p.γ * J.size
  have hl : J.lo ≤ d := by
    have h := mul_le_of_le_one_left J.size_nonneg p.le_one
    unfold d
    linarith [show J.size = J.hi - J.lo from rfl]
  have hh : d ≤ J.hi := sub_le_self _ (mul_nonneg p.nonneg J.size_nonneg)
  have jsub : J.Sub I := (t.grid k).sub i
  have st : (W.split I).Stable (I.through X d) := by
    let K : Zone := ⟨J.lo, d, hl⟩
    rw [show I.through X d = (I.cut K X).dom from (I.dom_cut K X).symm]
    exact (W.cut (J := K) ⟨jsub.1, hh.trans jsub.2⟩).dom
  rw [mul_assoc, two_mul]
  refine codim_aux ((W.split J).part W.active) (J.through X d) _ ?_ _ (W.enough J) ?_
  · rintro y ⟨act, near⟩
    obtain ⟨x, hx, cut⟩ := Zone.through_le_cut jsub s.law.toExact hh near
    rw [← (W.split J).proj_of_mem act]
    apply (W.split J).proj_mem_criterion
    intro a ha
    obtain ⟨z, hz, hz'⟩ := s.active_cover r h c T H k core a ha
      (show (W.split I).proj {a} x ∈ _ from ⟨⟨_, rfl⟩, st _ hx⟩)
    have hz'' := r.lane k (W.cut jsub {a} cut)
    rwa [Mor.mem_pull, RelA.eq_of_mulVal_bot _ (G.mulVal i) hz'' hz']
  · rw [Zone.len_through s.law hl hh, J.len_at s.law]
    exact le_of_eq (by unfold d Zone.size; ring)

end Sail

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena

/-!
## Columns in an arena

Accounting for exceptional banks at margins of the offset shift and grading.

-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena

open scoped Ac
open BiproData

variable {C : Ac} [Abel C]

section
variable {p : Pace} {I : Zone} {n : ℕ}

theorem Grid.sum_size (g : Grid I n) :
    ∑ i, (g.layer i).size = I.size := by
  have h := (Fin.sum_univ_succ g.pt).symm.trans (Fin.sum_univ_castSucc g.pt)
  rw [g.start, g.finish] at h
  simp only [Zone.size, Grid.layer, Finset.sum_sub_distrib]
  linarith

private theorem sum_aux {ι : Type} [Fintype ι] (x y : ι → ℝ) (u : Finset ι) {c : ℝ}
    (hc : 0 ≤ c) (hy : ∀ i, 0 ≤ y i)
    (all : ∀ i, x i ≤ y i) (good : ∀ i ∉ u, x i ≤ c * y i)
    (loss : ∑ i ∈ u, y i ≤ p.γ * ∑ i, y i) :
    ∑ i, x i ≤ (c + p.γ) * ∑ i, y i := by
  classical
  rw [← Finset.sum_add_sum_compl u x, add_comm, add_mul]
  gcongr
  · rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (g := fun i => c * y i)
      (fun i hi => good i (Finset.mem_compl.mp hi))).trans <|
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => mul_nonneg hc (hy i))
  · exact (Finset.sum_le_sum (fun i _ => all i)).trans loss

theorem Pace.sum_cols {c M : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ M) (x : Fin p.N → ℝ)
    (all : ∀ j, x j ≤ M) (good : ∀ j, p.stride ≤ j.val → x j ≤ c * M) :
    ∑ j, x j ≤ (c + p.γ) * ∑ _ : Fin p.N, M := by
  let u := (Finset.univ : Finset (Fin p.N)).filter fun j => j.val < p.stride
  have hcard : u.card ≤ p.stride := by
    calc
      _ ≤ (Finset.range p.stride).card :=
        Finset.card_le_card_of_injOn Fin.val
          (fun j h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2) Fin.val_injective.injOn
      _ = _ := Finset.card_range _
  refine sum_aux _ _ u hc (fun _ => hm) all (fun j hj => good j (by simpa [u] using hj)) ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast hcard) p.stride_le) hm

section

variable [Measured C] {X : Win C} {r : ℝ}

theorem Grid.sum_len (g : Grid I n) (hx : Win.Law X r) :
    ∑ i, len C ((g.layer i).atW X) = len C (I.atW X) := by
  simp only [Zone.len_at _ hx, ← Finset.sum_mul, sum_size]

theorem Tide.sum_le (t : Tide p I n) (hx : Win.Law X r) (x : Fin p.N → Fin (n + 1) → ℝ)
    (all : ∀ j i, x j i ≤ len C (((t.grid j).layer i).atW X))
    (good : ∀ j i, p.stride ≤ j.val → i ∉ t.rim →
      x j i ≤ 2 * p.γ * len C (((t.grid j).layer i).atW X)) :
    ∑ j, ∑ i, x j i ≤
      4 * p.γ * ∑ j, ∑ i, len C (((t.grid j).layer i).atW X) := by
  have hγ := p.nonneg
  simp only [Grid.sum_len _ hx]
  rw [show 4 * p.γ = (2 * p.γ + p.γ) + p.γ by ring]
  refine Pace.sum_cols (by linarith) ((len C).nonneg _) _
    (fun j => (Finset.sum_le_sum (fun i _ => all j i)).trans_eq ((t.grid j).sum_len hx))
    (fun j hj => ?_)
  rw [← (t.grid j).sum_len hx]
  refine sum_aux _ _ t.rim (by linarith) (fun _ => Length.nonneg ..) (all j)
    (fun i => good j i hj) ?_
  simp only [Zone.len_at _ hx, ← Finset.sum_mul, Grid.sum_size]
  have : 0 ≤ r := hx.nonneg
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (t.loss j) this

end
end

variable [Measured C] {b : Board} {p : Pace} {full : Zone} {tiny : ℝ}
variable {A B : C} {α : Type} [Fintype α] {X : α → Win C}
variable (s : ∀ a, Sail b p full tiny (X a)) (K : α → Zone)
variable (P : On (fun c : α × Fin p.N => (K c.1).atW (X c.1)) A)

/-- Shift all copies by the wind of high side h. -/
def sweep (h : b.High) : Mor A A :=
  P.desc fun c => ((s c.1).wind h).leg (K c.1) (fun k => P.incl (c.1, k)) c.2

theorem incl_sweep (h) (a j) :
    P.incl (a, j) ≫ₐ sweep s K P h =
      ((s a).wind h).leg (K a) (fun k => P.incl (a, k)) j := P.incl_desc _ _

theorem sweep_gap (h) :
    len C A - (len C).rk (sweep s K P h) ≤ 2 * p.γ * len C A := by
  let T := (sweep s K P h).range
  refine (P.codim_le T (fun _ => le_rfl)).trans ?_
  rw [P.length_eq (len C), Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  let W := (s a).wind h
  rw [two_mul]
  refine Pace.sum_cols p.nonneg ((len C).nonneg ((K a).atW (X a))) _
    (fun j => sub_le_self _ (Length.sb_nonneg ..)) (fun k hk => ?_)
  have he : (W.split (K a)).part W.active ≤ (P.incl (a, k)).pull T := by
    apply Split.part_le
    intro u hu x hx
    obtain ⟨j, ej⟩ := W.reach k hk u
    refine ⟨P.incl (a, j) x, ?_⟩
    rw [← Mor.seq_apply, incl_sweep, W.leg_apply _ _ hx, W.send_eq _ hu ej]
  exact (sub_le_sub_left ((len C).sb_mono he) _).trans (W.enough _)

/-- The displayed slot at a column is its image by the leg.
On windows of sufficient depth, these swept slots are still nearly spanning. -/
theorem slots_span (h)
    (ok : ∀ a, (K a).size ∈ p.thick ∨ b.Late h ∧ (K a).size ∈ p.thin)
    (F : b.H h → Sb A)
    (hf : ∀ a j v, (((s a).wind h).leg (K a) (fun k => P.incl (a, k)) j).push
      ((s a).slot (K a) h v) ≤ F v) :
    (len C).Spans F (3 * p.γ * len C A) := by
  have hs : (len C).Spans (fun v => P.collect (fun c => (s c.1).slot (K c.1) h v))
      (p.γ * len C A) := by
    rw [P.length_eq (len C), Finset.mul_sum]
    exact .collect P (fun c => (s c.1).slot_spans _ _ (ok _))
  refine ((hs.push (sweep s K P h)).mono (by linarith [sweep_gap s K P h])).of_le ?_
  intro v
  rw [Mor.push_le_iff, P.collect_le]
  rintro ⟨a, j⟩
  rw [← Mor.seq_pull, incl_sweep, ← Mor.push_le_iff]
  exact hf a j v

variable {ε : ℝ}

/-- Through the early grades: high layouts have bounded defect
and display all slots, shifted by winds. -/
structure Flying (D : Highs (len C) A b ε) (fee : ℝ) : Prop where
  defect (h) : (D.high h).defect (len C) ≤ fee * p.γ * len C A
  showSlot (h a j v) :
    (((s a).wind h).leg (K a) (fun k => P.incl (a, k)) j).push ((s a).slot (K a) h v) ≤
      (D.high h).image v

variable {n : ℕ}

include s in
/-- Target codimension estimate, ignoring end effects. -/
theorem codim_down (t : ∀ a, Tide p (K a) n)
    (Q : On (fun c : Fin (n + 1) × (α × Fin p.N) =>
      (((t c.2.1).grid c.2.2).layer c.1).atW (X c.2.1)) B)
    (T : Sb B) (good : ∀ i a (k : Fin p.N), p.stride ≤ k.val → i ∉ (t a).rim →
      let J := ((t a).grid k).layer i
      len C (J.atW (X a)) - (len C).sb ((Q.incl (i, a, k)).pull T) ≤
        2 * p.γ * len C (J.atW (X a))) :
    len C B - (len C).sb T ≤ 4 * p.γ * len C B := by
  refine (Q.codim_le T (fun _ => le_rfl)).trans ?_
  rw [Q.length_eq (len C), Fintype.sum_prod_type_right, Fintype.sum_prod_type_right
    (α₁ := Fin (n + 1))]
  simp only [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  exact (t a).sum_le (s a).law _ (fun _ _ => sub_le_self _ (Length.sb_nonneg ..))
    (fun k i => good i a k)

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena
