module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Compensation

/-!
# Nested prefix schedule

For the generation theorem, make a countable chain of prefixes in
advance, all contained in a single compensating word. The kth stage
starts with prefix `T k` at width `c k`, ends at `T (k+1)`,
and supplies intermediate-width trials with a bank at the end. The
bank marked words are later in speed than all prescribed guards and
the trial prefix. The remaining increment is plain.

Needs centers only nondecreasing. Centers may be negative.
No summability required because of the supply's heading property.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open Filter

variable {I : Type}

def TrialStep (U : UFrame I) (K : I → Kit) (F : Face) (G A B : I → Tokens)
    (x y : Col → ℚ) : Prop :=
  ∀ z : Col → ℚ, F.supports z → x ≤ z → z ≤ y →
    ∀ n : ℕ, ∃ (P : I → Tokens) (m : I → Marker), ∀ᶠ i in U.f,
      let b : Bank := ⟨n,m i⟩
      (m i).For F ∧ A i ⊆ P i ∧ P i ⊆ B i ∧ b.union ⊆ B i ∧
        (P i).width = z ∧ Tokens.Plain (B i \ P i) ∧
        (K i).Before (G i ∪ P i) b.union

structure PrefixSchedule (U : UFrame I) (K : I → Kit) (F : Face) (r : I → Set ℕ)
    (G : I → Tokens) (c : ℕ → Col → ℚ)
    (Z : I → Tokens) (T : ℕ → I → Tokens) : Prop where
  usage : Usage U K F r Z
  before : ∀ᶠ i in U.f, (K i).Before (G i) (Z i)
  width_zero : ∀ᶠ i in U.f, (Z i).width = 0
  subset (k) : ∀ᶠ i in U.f, T k i ⊆ Z i
  succ (k) : ∀ᶠ i in U.f, T k i ⊆ T (k+1) i
  width (k) : ∀ᶠ i in U.f, (T k i).width = c k
  trial (k) : TrialStep U K F G (T k) (T (k+1)) (c k) (c (k+1))

namespace Lane

def bank (l : Lane) (F : Face) (b j : ℕ) : Bank :=
  ⟨l.n,l.marker F b j⟩

theorem bank_subset {F : Face} {l : Lane} (s : F ⊆ l.shape) (b j) :
    (l.bank F b j).union ⊆ l.cell b j :=
  Bank.union_subset fun i => marker_subset s b j i.isLt

theorem unmarked_before_bank {A : Tokens} {l : Lane} {b j}
    (s : A ⊆ l.cell b j) (a : A.Unmarked) (K : Kit) (F) :
    K.Before A (l.bank F b j).union :=
  fun _ t _ u => by
    obtain ⟨i,u⟩ := Bank.mem_union.mp u
    exact unmarked_before s a K F i.val _ t _ u

end Lane

variable {U : UFrame I} {K : I → Kit} {F : Face} {r : I → Set ℕ} {G A : I → Tokens}
variable {l : I → Lane}

theorem Drawer.bank {b j} (d : Drawer U K F l r b j) :
    let X i := ((l i).bank F (b i) (j i)).union
    Usage U K F r X ∧ ∀ᶠ i in U.f, X i ⊆ (l i).cell (b i) (j i) := by
  intro X
  have s : ∀ᶠ i in U.f, X i ⊆ (l i).cell (b i) (j i) :=
    d.lane.mono fun _ h => Lane.bank_subset h.2 _ _
  exact ⟨d.usage s (Eventually.of_forall fun _ =>
    Bank.fits (Lane.marker_for _ _ _ _).2.2)
    (Eventually.of_forall fun _ => Bank.regular rfl),s⟩

theorem WellStocked.face (h : WellStocked U K F) {F' : Face} (s : F' ⊆ F) :
    WellStocked U K F' := by
  obtain ⟨_,x,hx⟩ := h.has_heading
  obtain ⟨_,y,hy⟩ := h.has_opening
  exact ⟨h.inflating,h.lowMarks,⟨_,x,hx.mono fun _ p =>
    ⟨⟨⟨p.has.1,s.trans p.has.2⟩,p.le,p.before⟩,p.covers⟩⟩, ⟨_,y,hy.mono fun _ p =>
    ⟨⟨p.has.1,s.trans p.has.2⟩,p.le⟩⟩⟩

namespace PrefixSchedule

private structure Good (U : UFrame I) (K : I → Kit) (F : Face) (r : I → Set ℕ)
    (G : I → Tokens) (x : Col → ℚ) (A : I → Tokens) : Prop where
  usage : Usage U K F r A
  ok : ∀ᶠ i in U.f, (K i).Before (G i) (A i) ∧ (A i).width = x

private theorem step {x y} (h : Leading U K F l) (role : HasRole U r)
    (w : ∀ᶠ i in U.f, G i ⊆ (K i).tokens) (v : BatchSpare U G)
    (sx : F.supports x) (sy : F.supports y) (xy : x ≤ y)
    (a : Good U K F r G x A) :
    ∃ B, Good U K F r G y B ∧ (∀ᶠ i in U.f, A i ⊆ B i) ∧ TrialStep U K F G A B x y := by
  obtain ⟨b,j,d,e⟩ := h.fresh role (v.union a.usage.spare.batchSpare)
    (a.usage.valid.mp (w.mono fun _ w => Finset.union_subset w))
  obtain ⟨um,sm⟩ := d.bank
  have w0 := Wallet.const h.1 (F.supports_zero (X:=ℚ))
  obtain ⟨uc,sc⟩ := d.bar w0 (Wallet.const h.1 (sy.sub sx))
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => sub_nonneg.mpr xy)
  refine ⟨_,⟨a.usage.union (uc.union um),?_⟩,Eventually.of_forall fun _ =>
    Finset.subset_union_left, ?_⟩
  · filter_upwards [a.ok,e,sm,sc] with i a e m c
    have f := Lane.unmarked_before_bank c.1 Lane.bar_steps.unmarked (K i) F
    refine ⟨a.1.union_right (e.mono Finset.subset_union_left (Finset.union_subset c.1 m)), ?_⟩
    rw [Tokens.width_union
      (e.mono Finset.subset_union_right (Finset.union_subset c.1 m)).disjoint,
      Tokens.width_union f.disjoint,c.2,Bank.width,add_zero,a.2,sub_zero,add_sub_cancel]
  · intro z sz xz zy n
    let P i := (l i).bar (b i) (j i) 0 (z-x)
    refine ⟨fun i => A i ∪ P i,fun i => (l i).marker F (b i) (j i),?_⟩
    have zx := sub_nonneg.mpr xz
    obtain ⟨-,sp⟩ := d.bar w0 (Wallet.const h.1 (sz.sub sx))
      (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => zx)
    filter_upwards [a.ok,e,sm,sp,h.1.eventually (eventually_ge_atTop n)] with i a e m p h
    have q : P i ⊆ (l i).bar (b i) (j i) 0 (y-x) := by
      rw [←Lane.bar_union zx (sub_le_sub zy (le_refl x))]
      exact Finset.subset_union_left
    have s : Bank.union ⟨n, (l i).marker F (b i) (j i)⟩ ⊆
        ((l i).bank F (b i) (j i)).union := Bank.union_subset_of_le _ h
    refine ⟨Lane.marker_for _ _ _ _,Finset.subset_union_left,
      Finset.union_subset_union (Finset.Subset.refl _) (q.trans Finset.subset_union_left),
      s.trans (Finset.subset_union_right.trans Finset.subset_union_right),?_,?_,?_⟩
    · unfold P
      rw [Tokens.width_union (e.mono Finset.subset_union_right p.1).disjoint,
        a.2,p.2,sub_zero,add_sub_cancel]
    · have c := Lane.bar_steps (l:=l i) (b:=b i) (j:=j i) (x:=0) (y:=y-x)
      apply (c.plain.union ((l i).bank F (b i) (j i)).plain).mono
      intro t ht
      obtain ⟨u,v⟩ := Finset.mem_sdiff.mp ht
      exact (Finset.mem_union.mp u).resolve_left fun a => v (Finset.subset_union_left a)
    · rw [← Finset.union_assoc]
      exact (e.mono (Finset.Subset.refl _) (s.trans m)).union_left
        ((Lane.unmarked_before_bank p.1 Lane.bar_steps.unmarked (K i) F).mono
          (Finset.Subset.refl _) s)

theorem build {c : ℕ → Col → ℚ} (s : WellStocked U K F) (role : HasRole U r)
    (w : ∀ᶠ i in U.f, G i ⊆ (K i).tokens) (v : BatchSpare U G)
    (supp : ∀ k, F.supports (c k)) (le : ∀ k, c k ≤ c (k+1)) :
    ∃ Z T, PrefixSchedule U K F r G c Z T := by
  classical
  obtain ⟨l,h⟩ := s.has_heading
  obtain ⟨A,u,a⟩ := h.leading.refill role v w (Wallet.const h.1 (supp 0))
  let st k := {B // Good U K F r G (c k) B}
  let seed : st 0 := ⟨A,u,a.mono fun _ a => ⟨a.1,a.2.2⟩⟩
  have ind (k) (a : st k) : ∃ b : st (k+1), (∀ᶠ i in U.f, a.val i ⊆ b.val i) ∧
      TrialStep U K F G a.val b.val (c k) (c (k+1)) := by
    obtain ⟨B,f,g⟩ := step h.leading role w v (supp k) (supp _) (le k) a.property
    exact ⟨⟨B,f⟩,g⟩
  choose next hn using ind
  let t := Nat.rec (motive:=st) seed next
  let T k := (t k).val
  obtain ⟨Y,y,p⟩ := s.inflating.usage_cover (fun k => (t k).property.usage)
  let X i := (Y i).filter fun t => ∀ u ∈ G i, (K i).score u < (K i).score t
  have x : Usage U K F r X := y.mono (Eventually.of_forall fun _ => Finset.filter_subset _ _)
  obtain ⟨Z,z,q⟩ := h.compensate role x.toAllowed
    (w.mp (x.valid.mono fun _ x => Finset.union_subset x))
    (x.spare.batchSpare.union v) (Eventually.of_forall fun _ => Finset.subset_union_left)
    (Wallet.const h.1 (F.supports_zero (X:=ℚ)))
  refine ⟨_,T,x.union z,?_,q.mono (fun _ q => q.2.2),?_,fun k => (hn k (t k)).1,
    fun k => (t k).property.ok.mono fun _ a => a.2,fun k => (hn k (t k)).2⟩
  · refine q.mono fun _ q => Kit.Before.union_right ?_
      (q.2.1.mono Finset.subset_union_right (Finset.Subset.refl _))
    exact fun _ g _ a => (Finset.mem_filter.mp a).2 _ g
  · intro k
    filter_upwards [p k,(t k).property.ok] with _ s a
    exact fun _ t => Finset.subset_union_left
      (Finset.mem_filter.mpr ⟨s t,fun _ g => a.1 _ g _ t⟩)

theorem mono {c Z T} (s : PrefixSchedule U K F r G c Z T) {n m} (h : n ≤ m) :
    ∀ᶠ i in U.f, T n i ⊆ T m i := by
  induction h with
  | refl => exact Eventually.of_forall fun _ => Finset.Subset.refl _
  | step _ ih => exact (s.succ _).mp (ih.mono fun _ t => t.trans)

end PrefixSchedule
end OAI.NumberTheory.Langlands.LatticeModifications.Supply
