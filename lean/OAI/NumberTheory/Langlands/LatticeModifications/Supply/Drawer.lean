module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Fresh
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Marks

/-!
# Drawing from fresh cells in filtered kits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open Filter

theorem Lane.marker_for (l : Lane) (F b j) : (l.marker F b j).For F :=
  ⟨rfl,rfl,Marker.fits_iff.mpr fun _ h => Face.name_mem h⟩

theorem Lane.marker_subset {F : Face} {l : Lane} (f : F ⊆ l.shape) (b j) {i} (h : i < l.n) :
    ((l.marker F b j).copy i).word ⊆ l.cell b j := by
  intro _ t
  obtain ⟨_,i,rfl⟩ := Marker.mem_word.mp t
  exact mem_cell_iff.mpr (.inr ⟨_,f (Face.name_mem i),_,_,h,rfl⟩)

theorem Tokens.Unmarked.before_marker {A : Tokens} (a : A.Unmarked) {K : Kit} {m : Marker}
    (h : ∀ t ∈ A, K.key t.addr ≤ K.key m.addr) : K.Before A m.word :=
  Kit.before_word fun t tA => by
    rw [Kit.score,Marker.score,Prod.Lex.toLex_lt_toLex]
    rcases lt_or_eq_of_le (h _ tA) with lt|eq
    · exact .inl lt
    · refine .inr ⟨eq,?_⟩
      cases e : t.kind with
      | mark => exact (a _ tA _ _ e).elim
      | _ => simp; split <;> decide

theorem Lane.unmarked_before {A : Tokens} {l : Lane} {b j}
    (s : A ⊆ l.cell b j) (a : A.Unmarked) (K : Kit) (F i) :
    K.Before A ((l.marker F b j).copy i).word :=
  a.before_marker fun _ t => le_of_eq (congrArg _ (cell_addr (s t)))

theorem Lane.cell_subset {l : Lane} {b j} (p : b ≤ l.n) (q : j ≤ l.n) :
    l.cell b j ⊆ l.tokens :=
  fun _ t => mem_tokens_iff.mpr ⟨_,p,_,q,t⟩

variable {I : Type} {U : UFrame I} {K : I → Kit} {F : Face} {l : I → Lane}
variable {b j : I → ℕ} {r : I → Set ℕ}
variable {A : I → Tokens}

namespace Drawer

theorem valid (d : Drawer U K F l r b j) :
    ∀ᶠ i in U.f, (l i).cell (b i) (j i) ⊆ (K i).tokens := by
  filter_upwards [d.lane,d.batch.le,d.role.le] with _ h p q
  exact (Lane.cell_subset p q).trans h.1

theorem roles (d : Drawer U K F l r b j) :
    ∀ᶠ i in U.f, ∀ t ∈ (l i).cell (b i) (j i), t.addr.role ∈ r i :=
  d.mem.mono fun _ m _ t => by rw [Lane.cell_addr t]; exact m

theorem spare (d : Drawer U K F l r b j) :
    Spare U (fun i => (l i).cell (b i) (j i)) :=
  ⟨d.batch.buffered (Eventually.of_forall fun _ _ t => by rw [Lane.cell_addr t]; exact ⟨rfl,le_rfl⟩),
   d.role.buffered (Eventually.of_forall fun _ _ t => by rw [Lane.cell_addr t]; exact ⟨rfl,le_rfl⟩)⟩

theorem usage (d : Drawer U K F l r b j)
    (s : ∀ᶠ i in U.f, A i ⊆ (l i).cell (b i) (j i))
    (f : ∀ᶠ i in U.f, (A i).Fits F)
    (g : ∀ᶠ i in U.f, (A i).Regular) : Usage U K F r A :=
  ⟨⟨s.mp (d.valid.mono fun _ h s => s.trans h), f⟩,g,
    s.mp (d.roles.mono fun _ h s _ t => h _ (s t)),d.spare.mono s⟩

theorem ammo (d : Drawer U K F l r b j) {y} (w : Wallet U F l y) :
    let X i := (l i).ammo (b i) (j i) F (y i)
    Usage U K F r X ∧
      ∀ᶠ i in U.f, X i ⊆ (l i).cell (b i) (j i) ∧ (X i).Unmarked ∧ (X i).width = y i := by
  intro X
  have h : ∀ᶠ i in U.f, X i ⊆ (l i).cell (b i) (j i) ∧ (X i).Fits F ∧ (X i).Unmarked ∧
      (X i).width = y i := by
    filter_upwards [d.lane,w.current,w.grid,w.bound] with _ p s g t
    exact Lane.ammo_spec p.2 (s.mono fun _ h =>
      Face.mem_onSlots.mpr ⟨p.2 h,Face.slot_mem h⟩) g t (by unfold Lane.capacity; omega)
  exact ⟨d.usage (h.mono fun _ h => h.1) (h.mono fun _ h => h.2.1)
    (h.mono fun _ h => h.2.2.1.regular),h.mono fun _ h => ⟨h.1,h.2.2⟩⟩

theorem bar (d : Drawer U K F l r b j) {x y} (u : Wallet U F l x) (w : Wallet U F l y)
    (p : ∀ᶠ i in U.f, 0 ≤ x i) (q : ∀ᶠ i in U.f, x i ≤ y i) :
    let X i := (l i).bar (b i) (j i) (x i) (y i)
    Usage U K F r X ∧
      ∀ᶠ i in U.f, X i ⊆ (l i).cell (b i) (j i) ∧ (X i).width = y i-x i := by
  intro X
  have s : ∀ᶠ i in U.f, X i ⊆ (l i).cell (b i) (j i) :=
    w.bound.mono fun _ t => Lane.bar_subset fun c => (le_abs_self _).trans ((t c).trans
      (Nat.cast_le.mpr (by unfold Lane.capacity; omega)))
  refine ⟨d.usage s ?_ (Eventually.of_forall fun _ => Lane.bar_steps.regular),?_⟩
  · filter_upwards [u.current,w.current] with _ a b
    refine Lane.bar_fits fun c t => ?_
    have : c ∉ F := fun h => t (Face.slot_mem h)
    rw [a c this,b c this]
  · filter_upwards [s,p,q,u.grid,w.grid,u.current,w.current,d.lane] with _ s p q a b x y k
    exact ⟨s,Lane.width_bar p q a b ((y.sub x).mono k.2)⟩

theorem marker (d : Drawer U K F l r b j) (g : Growing U l) :
    let X i := ((l i).marker F (b i) (j i)).word
    Usage U K F r X ∧
      ∀ᶠ i in U.f, X i ⊆ (l i).cell (b i) (j i) := by
  intro X
  have s : ∀ᶠ i in U.f, X i ⊆ (l i).cell (b i) (j i) := by
    filter_upwards [d.lane,g.eventually (eventually_gt_atTop 0)] with _ p h
    exact Lane.marker_subset p.2 _ _ h
  exact ⟨d.usage s (Eventually.of_forall fun _ => (Lane.marker_for _ _ _ _).2.2)
    (Eventually.of_forall fun _ => (Lane.marker_for _ _ _ _).regular),s⟩

end Drawer

namespace Leading

theorem drawer (h : Leading U K F l)
    (p : Pocket U l b) (q : Pocket U l j) (v : ∀ᶠ i in U.f, j i ∈ r i) :
    Drawer U K F l r b j :=
  ⟨h.2.mono fun _ h => h.has,p,q,v⟩

theorem later (h : Leading U K F l)
    (w : ∀ᶠ i in U.f, A i ⊆ (K i).tokens)
    (hi : ∀ᶠ i in U.f, (A i).nextBatch ≤ b i ∧ b i ≤ (l i).n)
    (v : ∀ᶠ i in U.f, j i ≤ (l i).n) :
    ∀ᶠ i in U.f, (K i).Before (A i) ((l i).cell (b i) (j i)) := by
  filter_upwards [h.2,w,hi,v] with i h w k v
  exact fun _ t _ s => h.before _ (w t) _ (Lane.cell_subset k.2 v s)
    (by rw [Lane.cell_addr s]; exact (Tokens.lt_nextBatch t).trans_le k.1)

/-- Drawer strictly after any given inventory. Only batch spare needed. -/
theorem fresh (h : Leading U K F l) (m : HasRole U r)
    (a : BatchSpare U A) (w : ∀ᶠ i in U.f, A i ⊆ (K i).tokens) :
    ∃ b j, Drawer U K F l r b j ∧
      ∀ᶠ i in U.f, (K i).Before (A i) ((l i).cell (b i) (j i)) := by
  have p := h.nextBatch a w
  obtain ⟨j,q,v⟩ := m.supply h.1
  exact ⟨_,_,h.drawer p q v,h.later w (p.le.mono fun _ e => ⟨le_rfl,e⟩) q.le⟩

theorem finalMarker (h : Leading U K F l) :
    FinalMarker U K F (fun i => (l i).last F) := by
  have s : ∀ᶠ i in U.f, ((l i).last F).word ⊆ (l i).cell (l i).n 0 := by
    filter_upwards [h.2,h.1.eventually (eventually_gt_atTop 0)] with _ h n
    exact Lane.marker_subset h.has.2 _ _ n
  constructor
  · filter_upwards [s,h.2] with _ s h
    exact ⟨Lane.marker_for _ _ _ _,s.trans ((Lane.cell_subset le_rfl (Nat.zero_le _)).trans h.has.1)⟩
  · exact (Pocket.zero (l:=l)).buffered (s.mono fun _ s _ t => by
      rw [Lane.cell_addr (s t)]; exact ⟨rfl,le_rfl⟩)
  · intro A a w
    have b := h.later w ((h.nextBatch a.batchSpare w).le.mono fun _ e => ⟨e,le_rfl⟩)
      (Eventually.of_forall fun _ => Nat.zero_le _)
    filter_upwards [b,s] with _ b s
    exact b.mono (Finset.Subset.refl _) s

end Leading

theorem Kit.Starts.before {K : Kit} {l : Lane} (h : K.Starts F l) {j} (q : j ≤ l.n)
    {X : Tokens} (s : X ⊆ l.cell 0 j) (x : X.Unmarked)
    (m : Marker) (v : m.word ⊆ K.tokens) : K.Before X m.word := by
  by_cases e : m.word.Nonempty
  · obtain ⟨_,t⟩ := e
    exact x.before_marker fun _ a => by
      rw [Lane.cell_addr (s a),← Marker.addr_of_mem t]; exact h.le _ (v t) _ q
  · exact fun _ _ _ t => (e ⟨_,t⟩).elim

/-- Fresh role in a specified lane, even at the earliest batch (for
billing amendments). -/
theorem ManyRoles.drawer (m : ManyRoles U r) (g : Growing U l)
    (h : ∀ᶠ i in U.f, (K i).Has F (l i))
    (p : Pocket U l b) (a : RoleSpare U A) :
    ∃ j, Drawer U K F l r b j ∧
      ∀ᶠ i in U.f, Disjoint (A i) ((l i).cell (b i) (j i)) := by
  let C i := (A i).filter fun t => t.addr.n = (l i).n
  have u : RoleSpare U C := a.mono (Eventually.of_forall fun _ => Finset.filter_subset _ _)
  obtain ⟨j,q,v,k⟩ := m.after g u (Eventually.of_forall fun _ _ t =>
    le_of_eq (Finset.mem_filter.mp t).2)
  refine ⟨j,⟨h,p,q,v⟩,k.mono fun _ k => Finset.disjoint_left.mpr fun t tA s => ?_⟩
  have e := k t (Finset.mem_filter.mpr ⟨tA,by rw [Lane.cell_addr s]; rfl⟩)
  rw [Lane.cell_addr s] at e
  exact lt_irrefl _ e

theorem Opening.fresh (h : Opening U K F l) (m : ManyRoles U r)
    (a : RoleSpare U A) :
    ∃ j, Drawer U K F l r (fun _ => 0) j ∧
      ∀ᶠ i in U.f, Disjoint (A i) ((l i).cell 0 (j i)) :=
  m.drawer h.1 (h.2.mono fun _ h => h.has) .zero a

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
