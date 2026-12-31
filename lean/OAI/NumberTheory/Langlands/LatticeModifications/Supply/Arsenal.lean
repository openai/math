module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-!
# Early increments and late ordinary refills
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply


open Filter

variable {I : Type} {U : UFrame I} {K : I → Kit} {F : Face} {l : I → Lane}
variable {A : I → Tokens} {r : I → Set ℕ}

/-- Fresh early refill at possibly signed width — slow compared to
every valid marker. -/
theorem Opening.signedAmmo (h : Opening U K F l) (m : ManyRoles U r)
    (a : RoleSpare U A) {x} (sx : F.supports x) :
    ∃ X, Usage U K F r X ∧ ∀ᶠ i in U.f,
      Disjoint (A i) (X i) ∧ (X i).Unmarked ∧ (X i).width = x ∧
      ∀ n : Marker, n.word ⊆ (K i).tokens → (K i).Before (X i) n.word := by
  obtain ⟨_,d,f⟩ := h.fresh m a
  obtain ⟨u,k⟩ := d.ammo (Wallet.const h.1 sx)
  refine ⟨_,u,?_⟩
  filter_upwards [h.2,d.role.le,f,k] with i s le dis k
  obtain ⟨t,b,e⟩ := k
  exact ⟨Finset.disjoint_of_subset_right t dis,b,e,s.before le t b⟩

/-- Plain refill after spare batch inventory. -/
theorem Leading.plainRefill (h : Leading U K F l) (m : HasRole U r)
    (a : BatchSpare U A) (w : ∀ᶠ i in U.f, A i ⊆ (K i).tokens)
    (batch : ℕ) {y} (p : Wallet U F l y) (q : ∀ᶠ i in U.f, 0 ≤ y i) :
    ∃ X, ∃ n : I → Marker, Usage U K F r X ∧ ∀ᶠ i in U.f,
      (n i).For F ∧ batch ≤ (n i).addr.batch ∧
      (X i).Plain ∧ (X i).width = y i ∧
      (K i).Marked (X i) (n i) ∧ (K i).Before (A i) (X i) := by
  let b i := (A i).nextBatch + batch
  have pb : Pocket U l b := (h.nextBatch a w).add_const h.1 batch
  obtain ⟨j,pj,mj⟩ := m.supply h.1
  have d := h.drawer pb pj mj
  obtain ⟨ux,x⟩ := d.bar (Wallet.const h.1 (x := 0) (fun _ _ => rfl)) p
    (Eventually.of_forall fun _ => le_rfl) q
  obtain ⟨um,s⟩ := d.marker h.1
  refine ⟨_,fun i => (l i).marker F (b i) (j i),ux.union um,?_⟩
  have late := h.later w (pb.le.mono fun _ k => ⟨Nat.le_add_right _ _,k⟩) pj.le
  filter_upwards [x,s,late] with i x s late
  have e : (K i).Before _ ((l i).marker F (b i) (j i)).word :=
    Lane.unmarked_before x.1 Lane.bar_steps.unmarked (K i) F 0
  refine ⟨Lane.marker_for ..,Nat.le_add_left ..,Lane.bar_steps.plain.union (Marker.plain _),
    ?_,e.marked,late.mono (Finset.Subset.refl _) (Finset.union_subset x.1 s)⟩
  rw [Tokens.width_union e.disjoint,x.2,Marker.width]
  simp

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
