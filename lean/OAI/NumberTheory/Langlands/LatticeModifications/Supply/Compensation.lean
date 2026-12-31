module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer

/-!
# Compensating an entire inventory with one refill
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open Filter

namespace Lane

theorem Listed.width_zero {t : Token} {l} (h : Listed l t) {c} (s : c ∉ l.shape) :
    t.width c = 0 := by
  cases e : t.kind with
  | step k =>
    have : c ≠ (t.slot,k) := fun w => s (w.symm ▸ (h.step e).1)
    simp [Token.width_of_step e,this]
  | dust F =>
    have : c ∉ F := by rw [(h.dust e).1]; exact fun w => s (Face.onSlots_subset _ _ w)
    simp [Token.width_of_dust e,this]
  | mark => simp [Token.width_of_mark e]

theorem history_mono (n) : Monotone (fun b => history b n) :=
  monotone_nat_of_le_succ fun b => by
    rw [history]
    exact Finset.subset_union_left

theorem history_of_lt {n} {l} {t : Token} (p : l ∈ pool n) (h : Listed l t)
    {b} (hb : t.addr.batch < b) : t ∈ history b n := by
  apply history_mono n hb
  dsimp
  rw [history]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,p,
    Finset.mem_biUnion.mpr ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le h.role),h.cell⟩⟩)

end Lane

variable {F : Face}

namespace Kit.Heads

variable {K : Kit} {l : Lane} {A : Tokens}

theorem supports (h : K.Heads F l) (a : A ⊆ K.tokens) (f : A.Fits F) :
    (l.shape.onSlots F.slots).supports A.width :=
  fun c s => Finset.sum_eq_zero fun t tA => by
    obtain ⟨_,_,sub,tL⟩ := h.covers t (a tA)
    by_cases u : c.1 = t.slot
    · exact (Lane.listed tL).width_zero fun tc => s (Face.mem_onSlots.mpr
        ⟨sub tc, u.symm ▸ f.1 _ tA⟩)
    · rw [Token.width,ite_eq_right u]

theorem subset_history (h : K.Heads F l) (a : A ⊆ K.tokens) {b} (bA : A.nextBatch ≤ b) :
    A ⊆ Lane.history b l.n :=
  fun t tA => by
    obtain ⟨_,p,-,tL⟩ := h.covers t (a tA)
    exact Lane.history_of_lt p (Lane.listed tL) ((Tokens.lt_nextBatch tA).trans_le bA)

theorem ammo (h : K.Heads F l) (a : A ⊆ K.tokens) (f : A.Fits F)
    {b} (bA : A.nextBatch ≤ b) (j)
    {y} (s : F.supports y) (g : ∀ c, Aligned l.n (y c)) (u : ∀ c, |y c| ≤ l.n) :
    let X := l.ammo b j F (y-A.width)
    X ⊆ l.cell b j ∧ X.Fits F ∧ X.Unmarked ∧ X.width = y-A.width := by
  intro X
  apply Lane.ammo_spec (m:=l.n + A.card) h.has.2
  · exact (s.mono fun _ t => Face.mem_onSlots.mpr ⟨h.has.2 t,Face.slot_mem t⟩).sub (h.supports a f)
  · exact fun c => (g c).sub (Aligned.width (fun _ t => h.le _ (a t)) _)
  · intro c
    rw [Nat.cast_add, Pi.sub_apply,sub_eq_add_neg]
    exact (abs_add_le _ _).trans (add_le_add (u c) (by simpa using Tokens.abs_width A c))
  · have := Finset.card_le_card (h.subset_history a bA)
    unfold Lane.capacity
    omega

end Kit.Heads

theorem Tokens.nextBatch_mono {A B : Tokens} (s : A ⊆ B) : A.nextBatch ≤ B.nextBatch :=
  Nat.add_le_add_right (Finset.sup_mono s) _

variable {I : Type} {U : UFrame I} {K : I → Kit} {l : I → Lane}
variable {r : I → Set ℕ} {A : I → Tokens}

theorem Drawer.compensation {b j} (d : Drawer U K F l r b j) (h : Heading U K F l)
    (a : Allowed U K F A) (bA : ∀ᶠ i in U.f, (A i).nextBatch ≤ b i)
    {y} (w : Wallet U F l y) :
    let X i := (l i).ammo (b i) (j i) F (y i - (A i).width)
    Usage U K F r X ∧
      ∀ᶠ i in U.f, X i ⊆ (l i).cell (b i) (j i) ∧ (X i).Unmarked ∧
        (K i).Before (A i) (X i) ∧ Tokens.width (A i ∪ X i) = y i := by
  intro X
  have k : ∀ᶠ i in U.f, X i ⊆ (l i).cell (b i) (j i) ∧ (X i).Fits F ∧ (X i).Unmarked ∧
      (X i).width = y i - (A i).width := by
    filter_upwards [h.2,a.valid,a.fits,bA,w.current,w.grid,w.bound] with _ h a f b s g u
    exact h.ammo a f b _ s g u
  refine ⟨d.usage (k.mono fun _ k => k.1) (k.mono fun _ k => k.2.1)
    (k.mono fun _ k => k.2.2.1.regular),?_⟩
  filter_upwards [k,h.leading.later a.valid (bA.and d.batch.le) d.role.le] with i k e
  obtain ⟨s,-,u,w⟩ := k
  have p := e.mono (Finset.Subset.refl _) s
  exact ⟨s,u,p,by rw [Tokens.width_union p.disjoint,w,add_sub_cancel]⟩

theorem Heading.compensate (h : Heading U K F l) (m : HasRole U r)
    (a : Allowed U K F A)
    {B : I → Tokens} (w : ∀ᶠ i in U.f, B i ⊆ (K i).tokens)
    (v : BatchSpare U B) (s : ∀ᶠ i in U.f, A i ⊆ B i)
    {y} (t : Wallet U F l y) :
    ∃ X, Usage U K F r X ∧ ∀ᶠ i in U.f, (X i).Unmarked ∧
      (K i).Before (B i) (X i) ∧ Tokens.width (A i ∪ X i) = y i := by
  obtain ⟨j,q,f⟩ := m.supply h.1
  have b := h.leading.nextBatch v w
  have d := h.leading.drawer b q f
  obtain ⟨u,k⟩ := d.compensation h a (s.mono fun _ s => Tokens.nextBatch_mono s) t
  refine ⟨_,u,?_⟩
  filter_upwards [k,h.leading.later w (b.le.mono fun _ e => ⟨le_rfl,e⟩) q.le] with _ k e
  exact ⟨k.2.1,e.mono (Finset.Subset.refl _) k.1,k.2.2.2⟩

theorem Leading.refill (h : Leading U K F l) (m : HasRole U r)
    (a : BatchSpare U A) (w : ∀ᶠ i in U.f, A i ⊆ (K i).tokens)
    {y} (t : Wallet U F l y) :
    ∃ X, Usage U K F r X ∧ ∀ᶠ i in U.f,
      (K i).Before (A i) (X i) ∧ (X i).Unmarked ∧ (X i).width = y i := by
  obtain ⟨_,_,d,v⟩ := h.fresh m a w
  obtain ⟨u,k⟩ := d.ammo t
  exact ⟨_,u,k.mp (v.mono fun _ v k => ⟨v.mono (Finset.Subset.refl _) k.1,k.2⟩)⟩

theorem Leading.refill_marked (h : Leading U K F l) (p : HasRole U r)
    (a : BatchSpare U A) (w : ∀ᶠ i in U.f, A i ⊆ (K i).tokens)
    {y} (t : Wallet U F l y) :
    ∃ X, ∃ (m : I → Marker), Usage U K F r X ∧ ∀ᶠ i in U.f, (m i).For F ∧
      (K i).Before (A i) (X i) ∧ (K i).Marked (X i) (m i) ∧ (X i).width = y i := by
  obtain ⟨b,j,d,v⟩ := h.fresh p a w
  obtain ⟨u,k⟩ := d.ammo t
  obtain ⟨n,s⟩ := d.marker h.1
  refine ⟨_,fun i => (l i).marker F (b i) (j i),u.union n,?_⟩
  filter_upwards [v,k,s] with i v k s
  have e : (K i).Before _ ((l i).marker F (b i) (j i)).word :=
    Lane.unmarked_before k.1 k.2.1 (K i) F 0
  exact ⟨Lane.marker_for _ _ _ _,v.mono (Finset.Subset.refl _) (Finset.union_subset k.1 s),
    e.marked,by rw [Tokens.width_union e.disjoint,Marker.width,add_zero,k.2.2]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
