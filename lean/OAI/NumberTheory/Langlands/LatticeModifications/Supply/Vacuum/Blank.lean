module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Calendar

/-!
# Blank payments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


open Classical
def snow (A : Tokens) : Tokens := A.filter (fun t => ¬ t.Dry)

lemma snow_sub (A) : snow A ⊆ A := filter_subset _ _

variable {A B C : Tokens} {t : Token}

lemma mem_snow : t ∈ snow A ↔ t ∈ A ∧ ¬ t.Dry := mem_filter

lemma snow_dust (tA : t ∈ snow A) : ∃ L, t.kind = .dust L := by
  by_contra! h; exact (mem_snow.mp tA).2 h

lemma snow_union : snow (A ∪ B) = snow A ∪ snow B := filter_union ..

lemma snow_sdiff : snow (A \ B) = snow A \ snow B := by
  ext; rw [mem_snow,Finset.mem_sdiff,Finset.mem_sdiff,mem_snow,mem_snow]; tauto

structure Blank (A : Tokens) : Prop where
  unmarked : A.Unmarked
  nil : A.width = 0

lemma Blank.union (a : Blank A) (b : Blank B) (d : Disjoint A B) : Blank (A ∪ B) :=
  ⟨forall_mem_union.mpr ⟨a.unmarked,b.unmarked⟩,by rw [Tokens.width_union d,a.nil,b.nil,add_zero]⟩

lemma Blank.sdiff (a : Blank A) (b : Blank B) (s : B ⊆ A) : Blank (A \ B) :=
  ⟨fun _ h => a.unmarked _ (mem_sdiff.mp h).1,
    by rw [Tokens.width_sdiff s,a.nil,b.nil,sub_self]⟩

lemma blank_empty : Blank ∅ := ⟨by simp [Tokens.Unmarked],Tokens.width_empty⟩

lemma blank_principal (a : Principal A B) : Blank (A \ B) := by
  refine ⟨?_,by rw [Tokens.width_sdiff a.subset,a.width,sub_self]⟩

  intro _ h _ _ e; obtain ⟨m,n⟩ := mem_sdiff.mp h
  exact n (a.marks _ m _ _ e)

lemma Blank.eq_empty (a : Blank A) (e : snow A = ∅) : A = ∅ := by
  have p (t) (m : t ∈ A) : t.width = t.pay.width := by
    have d : t.Dry := by
      by_contra n
      have := mem_snow.mpr ⟨m,n⟩
      simp [e] at this
    rcases d.width_cases with g|⟨_,_,_,g⟩
    · exact g
    · exact (a.unmarked _ m _ _ g).elim
  by_contra n
  obtain ⟨t,tA⟩ := nonempty_iff_ne_empty.mpr n
  have : 0 < A.width t.pay.col := by
    apply sum_pos'
    · intro u m
      rw [p _ m, Badge.width]
      exact ite_nonneg u.pay.pos.le le_rfl
    · exact ⟨_,tA,by rw [p _ tA,Badge.width,ite_eq_left rfl]; exact t.pay.pos⟩
  simp [a.nil] at this

lemma Blank.extract (a : Blank A) (s : C ⊆ snow A) :
    ∃ B ⊆ A, Blank B ∧ snow B = C := by
  have u := s.trans (snow_sub A)
  have n : C.width ≤ 0 := fun c => sum_nonpos fun t m => by
    obtain ⟨_,e⟩ := snow_dust (s m)
    rw [Token.width_of_dust e]; split <;> simp
  have p : 0 ≤ Tokens.width (A \ C) := by
    rw [Tokens.width_sdiff u,a.nil]; exact sub_nonneg.mpr n
  obtain ⟨X,g⟩ := Tokens.has_principal p

  have h : X ∪ C ⊆ A := union_subset (g.subset.trans sdiff_subset) u
  refine ⟨_,h,⟨fun _ m => a.unmarked _ (h m),?_⟩,?_⟩
  · have d : Disjoint X C := disjoint_sdiff_self_left.mono_left g.subset
    rw [Tokens.width_union d,g.width,Tokens.width_sdiff u,sub_add_cancel,a.nil]
  · ext; rw [mem_snow,mem_union]
    exact ⟨fun ⟨m,n⟩ => m.resolve_left fun x => n (g.plain.dry x),
      fun x => ⟨Or.inr x,(mem_snow.mp (s x)).2⟩⟩


def issue (T : Tray) (t : Token) := T.lookup t.addr.lane

abbrev Level := ℕ ×ₗ ℕ

def level (s : ℕ) (p : Ticket) : Level := toLex (p.draft.n,(page p s).card)

def pitch (T : Tray) (s : ℕ) (t : Token) := level s (issue T t)

def levels (T : Tray) (s : ℕ) (A : Tokens) := (snow A).image (pitch T s)

def steps (T : Tray) (s : ℕ) (A : Tokens) := (levels T s A).card

variable {T : Tray} {s : ℕ} {p : Ticket}

/-- All pitches limited. -/
def Cap (T : Tray) (s : ℕ) (p : Ticket) (A : Tokens) :=
  ∀ t ∈ snow A, pitch T s t ≤ level s p

def Early (T : Tray) (s : ℕ) (p : Ticket) (A : Tokens) :=
  ∀ t ∈ snow A, pitch T s t < level s p

/-- One peel, represented by an actual issue at that pitch. -/
structure Peel (T : Tray) (s : ℕ) (p : Ticket) (A : Tokens) : Prop where
  has : ∃ t ∈ snow A, issue T t = p
  eq : ∀ t ∈ snow A, pitch T s t = level s p

lemma Early.cap (h : Early T s p A) : Cap T s p A := fun t m => (h t m).le
lemma Peel.cap (h : Peel T s p A) : Cap T s p A := fun t m => (h.eq t m).le
lemma Cap.union (a : Cap T s p A) (b : Cap T s p B) : Cap T s p (A ∪ B) := by
  rw [Cap,snow_union]; exact forall_mem_union.mpr ⟨a,b⟩

lemma issue_mem (n : T.Names) (m : t ∈ T.kit.tokens) : issue T t ∈ T := (n.listed m).1

lemma steps_le (s : ℕ) (n : T.Names) (a : A ⊆ T.kit.tokens) : steps T s A ≤ T.card :=
  have h : levels T s A ⊆ T.image (level s) :=
    image_subset_iff.mpr fun _ t => mem_image_of_mem _ (issue_mem n (a (snow_sub _ t)))
  (card_le_card h).trans card_image_le

structure Chop (T : Tray) (s : ℕ) (p : Ticket) (A B : Tokens) : Prop where
  sub : B ⊆ A
  peel : Peel T s p B
  blank : Blank B
  early : Early T s p (A \ B)

lemma Chop.drop (k : Chop T s p A B) : steps T s (A \ B) < steps T s A := by
  apply card_lt_card
  constructor
  · apply image_subset_image
    rw [snow_sdiff]
    exact sdiff_subset
  · intro h
    obtain ⟨t,tB,-⟩ := k.peel.has
    have tA : t ∈ snow A :=
      mem_snow.mpr ⟨k.sub (snow_sub _ tB),(mem_snow.mp tB).2⟩
    obtain ⟨u,m,e⟩ := mem_image.mp (h (mem_image_of_mem _ tA))
    exact (k.early u m).ne (e.trans (k.peel.eq _ tB))

lemma chop_at (a : Blank A) (h : Cap T s p A) (m : t ∈ snow A) (e : issue T t = p) :
    ∃ B, Chop T s p A B := by
  obtain ⟨B,sub,b,k⟩ := a.extract (filter_subset (fun u => pitch T s u = level s p) _)
  refine ⟨_,sub,?_,b,?_⟩

  · constructor
    · exact ⟨t,by rw [k]; exact mem_filter.mpr ⟨m,by rw [pitch,e]⟩,e⟩
    · rw [k]
      exact fun _ m => (mem_filter.mp m).2
  · rw [Early,snow_sdiff,k]
    intro u n
    obtain ⟨m,n⟩ := mem_sdiff.mp n
    exact lt_of_le_of_ne (h u m) fun g => n (mem_filter.mpr ⟨m,g⟩)

lemma chop (a : Blank A) (T : Tray) (s : ℕ) (n : A ≠ ∅) : ∃ p B, Chop T s p A B := by
  obtain ⟨_,m,h⟩ := exists_max_image (snow A) (pitch T s)
    (nonempty_iff_ne_empty.mpr fun e => n (a.eq_empty e))
  exact ⟨_,chop_at a h m rfl⟩

lemma chop_two (a : Blank A) (b : Blank B) (T : Tray) (s : ℕ) :
    (A = ∅ ∧ B = ∅) ∨
    (∃ p C, Chop T s p A C ∧ Cap T s p B) ∨
    (∃ p C, Chop T s p B C ∧ Cap T s p A) := by
  rcases (snow A ∪ snow B).eq_empty_or_nonempty with e|n
  · exact Or.inl ⟨a.eq_empty (union_eq_empty.mp e).1,b.eq_empty (union_eq_empty.mp e).2⟩
  right
  obtain ⟨t,m,h⟩ := exists_max_image _ (pitch T s) n
  obtain ⟨f,g⟩ := forall_mem_union.mp h
  rcases mem_union.mp m with m|m
  · obtain ⟨_,k⟩ := chop_at a f m rfl
    exact Or.inl ⟨_,_,k,g⟩
  · obtain ⟨_,k⟩ := chop_at b g m rfl
    exact Or.inr ⟨_,_,k,f⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
