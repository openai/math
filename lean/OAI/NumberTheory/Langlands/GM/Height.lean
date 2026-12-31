module

public import OAI.NumberTheory.Langlands.GM.RootBracket

/-!
# Positive roots chosen by maximizing squared norm of their sum. Height.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}


variable (G)

lemma exists_halfRoots :
    ∃ s ∈ (roots G).powerset, ∀ t ∈ (roots G).powerset,
      wdot (∑ α ∈ t, α) (∑ α ∈ t, α) ≤ wdot (∑ α ∈ s, α) (∑ α ∈ s, α) :=
  Finset.exists_max_image _ (fun s => wdot (∑ α ∈ s, α) (∑ α ∈ s, α))
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩

def halfRoots : Finset (Weight G) := (exists_halfRoots G).choose

def summit : Weight G := ∑ α ∈ halfRoots G, α

variable {G}

def high : Weight G →+ ℚ := wdot (summit G)

lemma halfRoots_subset : halfRoots G ⊆ roots G :=
  Finset.mem_powerset.mp (exists_halfRoots G).choose_spec.1

lemma halfRoots_max {s} (hs : s ⊆ roots G) :
    wdot (∑ α ∈ s, α) (∑ α ∈ s, α) ≤ wdot (summit G) (summit G) :=
  (exists_halfRoots G).choose_spec.2 s (Finset.mem_powerset.mpr hs)

lemma high_pos (ha : α ∈ halfRoots G) : 0 < high α := by
  have he : ∑ β ∈ (halfRoots G).erase α, β = summit G - α := by
    rw [summit, eq_sub_iff_add_eq]
    exact Finset.sum_erase_add _ _ ha
  have hh := halfRoots_max ((Finset.erase_subset α _).trans halfRoots_subset)
  simp only [he, map_sub, AddMonoidHom.sub_apply] at hh
  rw [wdot_comm α (summit G)] at hh
  unfold high
  linarith [wdot_pos (mem_roots.mp (halfRoots_subset ha)).ne]

lemma high_neg (ha : Root α) (hn : α ∉ halfRoots G) : high α < 0 := by
  have hh := halfRoots_max (Finset.insert_subset (mem_roots.mpr ha) halfRoots_subset)
  rw [Finset.sum_insert hn, ← summit] at hh
  simp only [map_add, AddMonoidHom.add_apply] at hh
  rw [wdot_comm α (summit G)] at hh
  unfold high
  linarith [wdot_pos ha.ne]

lemma Root.high_ne (ha : Root α) : high α ≠ 0 :=
  if h : α ∈ halfRoots G then (high_pos h).ne' else (high_neg ha h).ne

structure Pos (α : Weight G) : Prop extends Root α where
  up : 0 < high α

lemma mem_halfRoots : α ∈ halfRoots G ↔ Pos α :=
  ⟨fun ha => ⟨mem_roots.mp (halfRoots_subset ha), high_pos ha⟩,
    fun ha => by_contra fun hn => ha.up.not_gt (high_neg ha.toRoot hn)⟩

lemma Root.sign (h : Diadem G) (ha : Root α) : Pos α ∨ Pos (-α) :=
  ha.high_ne.symm.lt_or_gt.imp (fun hp => ⟨ha,hp⟩)
    (fun hn => ⟨ha.neg h,by simpa using hn⟩)

structure Simple (α : Weight G) : Prop extends Pos α where
  atom : ∀ β γ, Pos β → Pos γ → α ≠ β + γ

lemma Simple.diff (h : Diadem G) (ha : Simple α) (hb : Simple β) : ¬ Root (α-β) := by
  intro hn
  rcases hn.sign h with hp|hp
  · exact ha.atom _ _ hp hb.toPos (sub_add_cancel _ _).symm
  · exact hb.atom _ _ hp ha.toPos (by abel)

lemma Simple.angle (h : Diadem G) (ha : Simple α) (hb : Simple β) (hne : α ≠ β) :
    wdot α β ≤ 0 :=
  ha.toRoot.obtuse h hb.toRoot hne (ha.diff h hb)

instance : Finite {α : Weight G // Simple α} :=
  Set.finite_coe_iff.mpr (finite_root.subset fun _ ha => ha.toRoot)

/-- Induct up from simple roots by addition. -/
lemma pos_induct (P : Weight G → Prop) (simple : ∀ α, Simple α → P α)
    (add : ∀ α β, Pos α → Pos β → Pos (α+β) → P α → P β → P (α+β)) :
    ∀ α, Pos α → P α := by
  classical
  by_contra! hn
  let S := (halfRoots G).filter (fun α => ¬ P α)
  have hS : S.Nonempty := by simpa [S, Finset.Nonempty, mem_halfRoots] using hn
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image S high hS
  obtain ⟨ha,hna⟩ := Finset.mem_filter.mp ha
  have ha := mem_halfRoots.mp ha
  have below (b) (hb : Pos b) (h : high b < high a) : P b :=
    by_contra fun e => h.not_ge (hmin b (Finset.mem_filter.mpr ⟨mem_halfRoots.mpr hb,e⟩))
  apply hna
  apply simple
  refine ⟨ha,?_⟩
  rintro b c hb hc rfl
  exact hna (add b c hb hc ha (below b hb (by rw [map_add]; linarith [hc.up]))
    (below c hc (by rw [map_add]; linarith [hb.up])))

lemma central_summit (h : Diadem G) (hx : Tangent G X)
    (hc : Commute (dHt (htOf (summit G))) X) : X.IsDiag := by
  intro i j hij
  by_contra hz
  have := congrArg (fun M : A => M i j) hc.eq
  simp only [dHt_eq, diagonal_mul, mul_diagonal, htOf_apply] at this
  rw [mul_comm (X i j)] at this
  have he : high (eps G i) = high (eps G j) := by
    exact_mod_cast mul_right_cancel₀ hz this
  exact (h.offdiag_root hx hij hz).high_ne (by rw [map_sub, he, sub_self])

def Dominant (w : Weight G) : Prop := ∀ α, Simple α → 0 ≤ wdot α w

lemma Dominant.pos {w : Weight G} (h : Dominant w) (ha : Pos α) : 0 ≤ wdot α w :=
  pos_induct (fun α => 0 ≤ wdot α w) h
    (fun _ _ _ _ _ hb hc => by rw [map_add, AddMonoidHom.add_apply]; exact add_nonneg hb hc)
    α ha

lemma Dominant.high_nonneg {w : Weight G} (h : Dominant w) : 0 ≤ high w := by
  rw [high, summit, map_sum, AddMonoidHom.finsetSum_apply]
  exact Finset.sum_nonneg fun _ ha => h.pos (mem_halfRoots.mp ha)

lemma dominant_summit : Dominant (summit G) :=
  fun α ha => by rw [wdot_comm]; exact ha.up.le
