module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Buffered gates and countable reservations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open Filter

variable {I : Type} {U : UFrame I} {K : I → Kit} {F : Face} {r : I → Set ℕ}
variable {A B : I → Tokens}

namespace Buffered

variable {p : Addr → ℕ}

theorem empty : Buffered U p (fun _ => ∅) :=
  ⟨id,tendsto_id,by simp⟩

theorem via_addr (a : Buffered U p A)
    (s : ∀ᶠ i in U.f, ∀ t ∈ B i, ∃ t' ∈ A i, t'.addr = t.addr) :
    Buffered U p B := by
  obtain ⟨f,u,h⟩ := a
  refine ⟨f,u,?_⟩
  filter_upwards [h,s] with _ h s t b
  obtain ⟨_,b,e⟩ := s t b
  rw [← e]; exact h _ b

theorem mono (a : Buffered U p A) (s : ∀ᶠ i in U.f, B i ⊆ A i) :
    Buffered U p B :=
  a.via_addr (s.mono fun _ s _ t => ⟨_,s t,rfl⟩)

theorem union (a : Buffered U p A) (b : Buffered U p B) :
    Buffered U p (fun i => A i ∪ B i) := by
  obtain ⟨f,u,h⟩ := a
  obtain ⟨g,v,k⟩ := b
  refine ⟨fun n => min (f n) (g n),tendsto_atTop.2 fun k =>
    (v.eventually (eventually_ge_atTop k)).mp
      ((u.eventually (eventually_ge_atTop k)).mono fun _ => le_min),?_⟩
  filter_upwards [h,k] with _ h k t e
  rcases Finset.mem_union.mp e with e|e
  · exact (Nat.add_le_add_left (min_le_left _ _) _).trans (h t e)
  · exact (Nat.add_le_add_left (min_le_right _ _) _).trans (k t e)

end Buffered

namespace Spare

theorem empty : Spare U (fun _ => ∅) :=
  ⟨Buffered.empty,Buffered.empty⟩

theorem mono (a : Spare U A) (s : ∀ᶠ i in U.f, B i ⊆ A i) : Spare U B :=
  ⟨a.batchSpare.mono s,a.roleSpare.mono s⟩

theorem union (a : Spare U A) (b : Spare U B) : Spare U (fun i => A i ∪ B i) :=
  ⟨a.batchSpare.union b.batchSpare,a.roleSpare.union b.roleSpare⟩

end Spare

namespace Allowed

theorem empty : Allowed U K F (fun _ => ∅) :=
  ⟨by simp,by simp [Tokens.fits_empty]⟩

theorem mono (a : Allowed U K F A) (s : ∀ᶠ i in U.f, B i ⊆ A i) :
    Allowed U K F B :=
  ⟨s.mp (a.valid.mono fun _ h s => s.trans h),s.mp (a.fits.mono fun _ h => h.mono)⟩

theorem enlarge (a : Allowed U K F A) {L : I → Kit} {G}
    (k : ∀ᶠ i in U.f, K i ≤ L i) (f : F ⊆ G) : Allowed U L G A :=
  ⟨a.valid.mp (k.mono fun _ h s => s.trans h.1),a.fits.mono fun _ h => h.enlarge f⟩

theorem union (a : Allowed U K F A) (b : Allowed U K F B) :
    Allowed U K F (fun i => A i ∪ B i) :=
  ⟨b.valid.mp (a.valid.mono fun _ v => Finset.union_subset v),
   b.fits.mp (a.fits.mono fun _ h => h.union)⟩

end Allowed

namespace Usage

theorem empty : Usage U K F r (fun _ => ∅) :=
  ⟨Allowed.empty,by simp [Tokens.regular_empty],by simp,Spare.empty⟩

theorem mono (a : Usage U K F r A) (s : ∀ᶠ i in U.f, B i ⊆ A i) :
    Usage U K F r B :=
  ⟨a.toAllowed.mono s,s.mp (a.regular.mono fun _ h => h.mono),
   s.mp (a.roles.mono fun _ h s _ t => h _ (s t)), a.spare.mono s⟩

theorem enlarge (a : Usage U K F r A) {L : I → Kit} {G} {r' : I → Set ℕ}
    (k : ∀ᶠ i in U.f, K i ≤ L i) (f : F ⊆ G) (s : ∀ᶠ i in U.f, r i ⊆ r' i) :
    Usage U L G r' A :=
  ⟨a.toAllowed.enlarge k f,a.regular,s.mp (a.roles.mono fun _ h s _ t => s (h _ t)),a.spare⟩

theorem union (a : Usage U K F r A) (b : Usage U K F r B) :
    Usage U K F r (fun i => A i ∪ B i) :=
  ⟨a.toAllowed.union b.toAllowed,b.regular.mp (a.regular.mono fun _ h => h.union),
   b.roles.mp (a.roles.mono fun _ u v => Finset.forall_mem_union.mpr ⟨u,v⟩),
   a.spare.union b.spare⟩

end Usage

variable {σ : Type*} [Countable σ] {W : σ → I → Tokens}

private theorem slower_nat (h : ℕ → ℕ → ℕ) (g : ∀ k, Tendsto (h k) atTop atTop) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ k, ∀ᶠ n in atTop, f n ≤ h k n := by
  classical
  let ok (n i) : Prop := ∀ k ∈ Finset.range i, i ≤ h k n
  let f n := Nat.findGreatest (ok n) n
  have t : Tendsto f atTop atTop := tendsto_atTop.2 fun i => by
    have h' : ∀ᶠ n in atTop, ok n i := (eventually_all_finset _).mpr fun k _ =>
      (g k).eventually (eventually_ge_atTop i)
    filter_upwards [h',eventually_ge_atTop i] with n hn ni
    exact Nat.le_findGreatest ni hn
  refine ⟨f,t,fun k => ?_⟩
  filter_upwards [t.eventually (eventually_gt_atTop k)] with n hn
  exact (Nat.findGreatest_spec (P:=ok n) (Nat.zero_le n) (by simp [ok])) k
    (Finset.mem_range.mpr hn)

private theorem slower (h : σ → ℕ → ℕ) (g : ∀ k, Tendsto (h k) atTop atTop) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ k, ∀ᶠ n in atTop, f n ≤ h k n := by
  cases isEmpty_or_nonempty σ
  · exact ⟨id,tendsto_id,isEmptyElim⟩
  obtain ⟨e,s⟩ := exists_surjective_nat σ
  obtain ⟨f,t,u⟩ := slower_nat (fun n => h (e n)) (fun n => g _)
  exact ⟨f,t,fun k => by obtain ⟨n,rfl⟩ := s k; exact u n⟩

theorem Inflating.buffered_cover (a : Inflating U K)
    (w : ∀ k, ∀ᶠ i in U.f, W k i ⊆ (K i).tokens)
    {p} (b : ∀ k, Buffered U p (W k)) :
    ∃ C, Buffered U p C ∧ (∀ i, C i ⊆ (K i).tokens) ∧
      ∀ k, ∀ᶠ i in U.f, W k i ⊆ C i := by
  choose h g q using b
  obtain ⟨f,t,u⟩ := slower h g
  let C i := (K i).tokens.filter fun t => p t.addr + f t.addr.n ≤ t.addr.n
  refine ⟨C,⟨f,t,Eventually.of_forall fun _ _ t => (Finset.mem_filter.mp t).2⟩,
    fun _ => Finset.filter_subset _ _,fun k => ?_⟩
  obtain ⟨n,hn⟩ := eventually_atTop.1 (u k)
  filter_upwards [w k,q k,a n] with i w q j t tW
  exact Finset.mem_filter.mpr ⟨w tW,
    (Nat.add_le_add_left (hn _ (j _ (w tW))) _).trans (q _ tW)⟩

theorem Inflating.spare_cover (a : Inflating U K)
    (w : ∀ k, ∀ᶠ i in U.f, W k i ⊆ (K i).tokens)
    (b : ∀ k, Spare U (W k)) :
    ∃ C, Spare U C ∧ (∀ i, C i ⊆ (K i).tokens) ∧ ∀ k, ∀ᶠ i in U.f, W k i ⊆ C i := by
  obtain ⟨X,x,v,h⟩ := a.buffered_cover w (fun k => (b k).batchSpare)
  obtain ⟨Y,y,-,g⟩ := a.buffered_cover w (fun k => (b k).roleSpare)
  exact ⟨fun i => X i ∩ Y i,⟨x.mono (Eventually.of_forall fun _ => Finset.inter_subset_left),
    y.mono (Eventually.of_forall fun _ => Finset.inter_subset_right)⟩,
    fun i => Finset.inter_subset_left.trans (v i),
    fun k => (g k).mp ((h k).mono fun _ t => Finset.subset_inter t)⟩

theorem Inflating.usage_cover (a : Inflating U K)
    (w : ∀ k, Usage U K F r (W k)) :
    ∃ C, Usage U K F r C ∧ ∀ k, ∀ᶠ i in U.f, W k i ⊆ C i := by
  classical
  obtain ⟨X,s,v,h⟩ := a.spare_cover (fun k => (w k).valid) (fun k => (w k).spare)
  let C i := (X i).filter fun t => t.slot ∈ F.slots ∧
    (∀ k d, t.kind = .mark k d → (t.slot,k) ∈ F) ∧
    (∀ k, t.kind ≠ .mark k true) ∧ t.addr.role ∈ r i
  have sub (i) : C i ⊆ X i := Finset.filter_subset _ _
  refine ⟨C,⟨⟨Eventually.of_forall fun i => (sub i).trans (v i),
    Eventually.of_forall fun _ => ⟨fun _ t => (Finset.mem_filter.mp t).2.1,
      fun _ t => (Finset.mem_filter.mp t).2.2.1⟩⟩,
    Eventually.of_forall fun _ _ t => (Finset.mem_filter.mp t).2.2.2.1,
    Eventually.of_forall fun _ _ t => (Finset.mem_filter.mp t).2.2.2.2,
    s.mono (Eventually.of_forall sub)⟩,
    fun k => ?_⟩
  filter_upwards [h k,(w k).fits,(w k).regular,(w k).roles] with i h f g r t tW
  exact Finset.mem_filter.mpr ⟨h tW,f.1 _ tW,f.2 _ tW,g _ tW,r _ tW⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
