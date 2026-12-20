module

public import OAI.NumberTheory.ShaFiniteness.Flags.Simple

/-!
# Finite grids of scores

`g : Levels` is a grid. A flag `x` lives on this grid (`g.Supports x`) if
the upper sets (cut filtration) change only at its points. Equivalently the
score law is concentrated on its points.

`g.flag a` makes a flag on this grid from an antitone list of cuts, one per
gap: the flag has this cut at thresholds in the gap (open-left, closed-right).
`g.round x` uses the cuts of the given flag at gap right endpoints; it clips
then rounds down scores. Both endpoints can carry mass just like any other
grid point.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Set Filter Topology

/-- Telescoping along a finite chain. -/
lemma sum_steps {A : Type*} [AddCommGroup A] {n : ℕ} (f : Fin (n+1) → A) :
    ∑ i : Fin n, (f i.castSucc - f i.succ) = f 0 - f (.last _) := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add]
  exact (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)

lemma sum_rises {A : Type*} [AddCommGroup A] {n : ℕ} (f : Fin (n+1) → A) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (.last _) - f 0 := by
  simpa only [← Finset.sum_neg_distrib, neg_sub] using congrArg Neg.neg (sum_steps f)

/-- A nonempty finite increasing list of real scores. -/
structure Levels where
  n : ℕ
  val : Fin (n+1) → ℝ
  strictMono : StrictMono val

namespace Levels

instance : CoeFun Levels (fun g => Fin (g.n+1) → ℝ) := ⟨val⟩

variable (g : Levels)

def lo := g 0
def hi := g (.last _)

@[simp] lemma val_zero : g 0 = g.lo := rfl
@[simp] lemma val_last : g (.last _) = g.hi := rfl

lemma lo_le (i) : g.lo ≤ g i := g.strictMono.monotone (Fin.zero_le _)

lemma le_hi (i) : g i ≤ g.hi := g.strictMono.monotone (Fin.le_last _)

lemma lo_le_hi : g.lo ≤ g.hi := g.lo_le _

def jump (i : Fin g.n) : ℝ := g i.succ - g i.castSucc

lemma lt_succ (i : Fin g.n) : g i.castSucc < g i.succ :=
  g.strictMono Fin.castSucc_lt_succ

lemma jump_pos (i) : 0 < g.jump i := sub_pos.mpr (g.lt_succ i)

lemma sum_jump : ∑ i, g.jump i = g.hi - g.lo := sum_rises g.val

lemma exists_Ioc {t} (hl : g.lo < t) (hr : t ≤ g.hi) :
    ∃ i : Fin g.n, g i.castSucc < t ∧ t ≤ g i.succ := by
  by_contra! h
  exact hr.not_gt (Fin.induction (motive := fun j => g j < t) hl h (.last _))

lemma exists_Ico {t} (hl : g.lo ≤ t) (hr : t < g.hi) :
    ∃ i : Fin g.n, g i.castSucc ≤ t ∧ t < g i.succ := by
  by_contra! h
  exact hr.not_ge (Fin.induction (motive := fun j => g j ≤ t) hl h (.last _))

@[elab_as_elim] lemma cases {P : ℝ → Prop} (t : ℝ)
    (lo : ∀ {t}, t ≤ g.lo → P t)
    (hi : ∀ {t}, g.hi < t → P t)
    (gap : ∀ {t} (i : Fin g.n), g i.castSucc < t → t ≤ g i.succ → P t) : P t := by
  rcases le_or_gt t g.lo with h|h
  · exact lo h
  rcases lt_or_ge g.hi t with k|k
  · exact hi k
  obtain ⟨i,u,v⟩ := g.exists_Ioc h k
  exact gap i u v

lemma succ_le {i : Fin g.n} {j} (h : g i.castSucc < g j) : g i.succ ≤ g j :=
  g.strictMono.monotone ((g.strictMono.lt_iff_lt).mp h)

variable {X : Type*} [Flags X]

/-- Upper cuts change only at the score levels, i.e. are determined
by the comparisons of these finitely many scores to the threshold. -/
def Supports (x : X) : Prop :=
  ∀ ⦃s t : ℝ⦄, (∀ i, s ≤ g i ↔ t ≤ g i) → cut x s = cut x t

/-- Extend a list of cuts, one per gap, to all thresholds. -/
def extend {L : Type*} [CompleteLattice L] (f : Fin g.n → L) (t : ℝ) : L :=
  ⨆ i, ⨆ (_ : t ≤ g i), Fin.cons (α := fun _ => L) ⊤ f i

/-- Make a step flag from an antitone list of cuts. -/
def flag (f : Fin g.n → Obj X) : X := assemble X (g.extend f)

abbrev flagF {L : Type*} [RankLat L] [FTh L] (f : Fin g.n → L) : F L :=
  g.flag f

/-- List of cuts at the right endpoints. -/
def sample (x : X) (i : Fin g.n) : Obj X := cut x (g i.succ)

/-- Clip scores to the grid interval and round down to grid points. -/
def round (x : X) : X := g.flag (g.sample x)

lemma sample_anti (x : X) : Antitone (g.sample x) :=
  fun _ _ h => antitone_cut x (g.strictMono.monotone (Fin.succ_le_succ_iff.mpr h))

section
variable {L : Type*} [CompleteLattice L] (f : Fin g.n → L)

lemma extend_anti : Antitone (g.extend f) :=
  fun _ _ h => iSup_mono fun _ => iSup_le fun k => le_iSup_of_le (h.trans k) le_rfl

lemma extend_eq {s t : ℝ} (h : ∀ i, s ≤ g i ↔ t ≤ g i) :
    g.extend f s = g.extend f t := by simp_rw [extend, h]

lemma extend_lo {t} (ht : t ≤ g.lo) : g.extend f t = ⊤ :=
  top_unique <| le_iSup_of_le 0 <| le_iSup_of_le ht <| by simp

lemma extend_hi {t} (ht : g.hi < t) : g.extend f t = ⊥ :=
  bot_unique <| iSup_le fun i => iSup_le fun k => (ht.not_ge (k.trans (g.le_hi i))).elim

variable {f}

lemma extend_gap (h : Antitone f) (i : Fin g.n) {t} (l : g i.castSucc < t) (r : t ≤ g i.succ) :
    g.extend f t = f i := by
  refine le_antisymm ?_ (le_iSup_of_le i.succ <| le_iSup_of_le r <| by simp)
  apply iSup_le
  intro j
  apply iSup_le
  intro k
  have ij : i.succ ≤ j := g.strictMono.lt_iff_lt.mp (l.trans_le k)
  cases j using Fin.cases with
  | zero => exact False.elim ((Fin.succ_pos i).not_ge ij)
  | succ j => simpa using h (Fin.succ_le_succ_iff.mp ij)
end

lemma eventually_left (t : ℝ) :
    ∀ᶠ s in 𝓝[≤] t, (∀ i, s ≤ g i ↔ t ≤ g i) := by
  refine eventually_all.mpr fun i => ?_
  rcases le_or_gt t (g i) with h|h
  · exact (eventually_mem_nhdsWithin).mono fun _ k => iff_of_true (le_trans k h) h
  · filter_upwards [Ioc_mem_nhdsLE h] with s hs using iff_of_false hs.1.not_ge h.not_ge

namespace Supports
variable {g} {x : X}

lemma mono {g' : Levels} (h : g.Supports x) (h' : range g ⊆ range g') :
    g'.Supports x := by
  intro s t hst
  apply h
  intro i
  obtain ⟨j, he⟩ := h' (mem_range_self i)
  rw [← he]
  exact hst j

lemma gap (h : g.Supports x) (i : Fin g.n)
    {t} (l : g i.castSucc < t) (r : t ≤ g i.succ) :
    cut x t = cut x (g i.succ) :=
  h fun _ => ⟨fun k => g.succ_le (l.trans_le k), r.trans⟩

variable [CutTheory X]

lemma lo (h : g.Supports x) {t} (ht : t ≤ g.lo) : cut x t = ⊤ :=
  tendsto_nhds_unique
    (tendsto_const_nhds.congr'
      ((eventually_le_atBot g.lo).mono fun _ hs =>
        h fun i => iff_of_true (ht.trans (g.lo_le i)) (hs.trans (g.lo_le i))))
    (tendsto_cut_bot x)

lemma hi (h : g.Supports x) {t} (ht : g.hi < t) : cut x t = ⊥ :=
  tendsto_nhds_unique
    (tendsto_const_nhds.congr'
      ((eventually_gt_atTop g.hi).mono fun _ hs =>
        h fun i => iff_of_false (not_le.mpr ((g.le_hi i).trans_lt ht))
          (not_le.mpr ((g.le_hi i).trans_lt hs))))
    (tendsto_cut_top x)

lemma cap (h : g.Supports x) : InCap g.lo g.hi x :=
  ⟨anchor_le_iff.mpr (h.lo le_rfl), le_anchor_iff.mpr (fun _ => h.hi)⟩

lemma cases_cut {P : Obj X → Prop} (h : g.Supports x)
    (top : P ⊤) (bot : P ⊥) (sample : ∀ i : Fin g.n, P (cut x (g i.succ))) (t : ℝ) :
    P (cut x t) := by
  cases t using g.cases with
  | lo k => rwa [h.lo k]
  | hi k => rwa [h.hi k]
  | gap i l r => rw [h.gap i l r]; exact sample i

lemma simple (h : g.Supports x) : Simple x :=
  (((finite_range (g.sample x)).insert ⊥).insert ⊤).subset
    (range_subset_iff.mpr <| h.cases_cut (.inl rfl) (.inr (.inl rfl))
      (fun i => .inr (.inr ⟨i, rfl⟩)))

lemma le {y : X} (hx : g.Supports x) (hy : g.Supports y)
    (h : ∀ i : Fin g.n, cut x (g i.succ) ≤ cut y (g i.succ)) : x ≤ y := by
  apply le_iff_cut.mpr
  intro t
  cases t using g.cases with
  | lo k => rw [hx.lo k, hy.lo k]
  | hi k => rw [hx.hi k, hy.hi k]
  | gap i l r => rw [hx.gap i l r, hy.gap i l r]; exact h i

lemma ext {y : X} (hx : g.Supports x) (hy : g.Supports y)
    (h : ∀ i : Fin g.n, cut x (g i.succ) = cut y (g i.succ)) : x = y :=
  le_antisymm (hx.le hy (fun i => (h i).le)) (hy.le hx (fun i => (h i).ge))

end Supports

variable [CutTheory X] {f : Fin g.n → Obj X}

lemma cut_flag_eq (f : Fin g.n → Obj X) : cut (g.flag f) = g.extend f :=
  cut_assemble <| isFil_bounded _ (g.extend_anti f)
    (fun t => tendsto_const_nhds.congr'
      ((g.eventually_left t).mono fun _ h => (g.extend_eq f h).symm))
    _ _ (fun _ => g.extend_lo f) (fun _ => g.extend_hi f)

lemma supports_flag (f : Fin g.n → Obj X) : g.Supports (g.flag f) := by
  intro s t h
  rw [cut_flag_eq, g.extend_eq f h]

lemma cut_flag (h : Antitone f) (i : Fin g.n) : cut (g.flag f) (g i.succ) = f i := by
  rw [cut_flag_eq]
  exact g.extend_gap h i (g.lt_succ i) le_rfl

lemma supports_round (x : X) : g.Supports (g.round x) := g.supports_flag _

lemma cut_round (x : X) (i : Fin g.n) : cut (g.round x) (g i.succ) = cut x (g i.succ) :=
  g.cut_flag (g.sample_anti x) i

lemma Supports.round {g : Levels} {x : X} (h : g.Supports x) : g.round x = x :=
  (g.supports_round x).ext h (g.cut_round x)

end Levels

end OAI.NumberTheory.ShaFiniteness
