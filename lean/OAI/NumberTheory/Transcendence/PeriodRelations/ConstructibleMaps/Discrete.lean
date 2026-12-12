module

public import OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps.Tactic

/-! # Discrete indices, sets, products, sums -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps

open Filter

universe u

instance : Rel PUnit.{u+1} := plain _
instance : Rel PEmpty.{u+1} := plain _
instance : Rel Bool := plain _
instance : Rel ℕ := plain _
instance : Rel ℤ := plain _
instance : Rel ℚ := plain _
instance (n : ℕ) : Rel (Fin n) := plain _

variable {α β γ : Type*} [Rel α] [Rel β] [Rel γ] {L : Lens}

/-- We use finsets only on discrete types. -/
instance [Discrete α] : Rel (Finset α) := plain _

instance : Stable (@id α) := ⟨fun _ _ h => h⟩

instance : Stable (@Function.comp α β γ) := by
  change Stable (fun (f : β → γ) (g : α → β) x => f (g x))
  ac_sync

instance : Stable (@Function.const α β) := by
  unfold Function.const
  ac_sync

instance [Full α] [Rigid α] : Stable (@ExistsUnique α) := by
  unfold ExistsUnique
  ac_sync

/-! ## Sets -/

instance : Rel (Set α) := inferInstanceAs (Rel (α → Prop))

instance [Full α] : Rigid (Set α) := inferInstanceAs (Rigid (α → Prop))

instance : Stable (@Set.ofPred α) := ⟨fun _ _ h => h⟩

instance : Stable (@Membership.mem α (Set α) _) := ⟨fun _ _ h => h⟩

instance [Full α] : Stable (@Set.Subset α) := by
  change Stable (fun s t : Set α => ∀ x, x ∈ s → x ∈ t)
  ac_sync

instance [Full α] : Stable (@LE.le (Set α) _) :=
  stable (@Set.Subset α)

instance : Stable (@Set.preimage α β) := by
  change Stable (fun (f : α → β) (t : Set β) => {x | f x ∈ t})
  ac_sync

instance [Full α] [Rigid β] : Stable (@Set.image α β) := by
  change Stable (fun (f : α → β) (s : Set α) => {y | ∃ x ∈ s, f x = y})
  ac_sync

instance [Full α] [Rigid β] : Stable (@Set.range β α) := by
  change Stable (fun (f : α → β) => {y | ∃ x, f x = y})
  ac_sync

instance : Stable (∅ : Set α) := by
  change Stable {_x : α | False}
  ac_sync

instance : Stable (Set.univ : Set α) := by
  change Stable {_x : α | True}
  ac_sync

instance : Stable (@Union.union (Set α) _) := by
  change Stable (fun s t : Set α => {x | x ∈ s ∨ x ∈ t})
  ac_sync

instance : Stable (@Inter.inter (Set α) _) := by
  change Stable (fun s t : Set α => {x | x ∈ s ∧ x ∈ t})
  ac_sync

instance : Stable (@Compl.compl (Set α) _) := by
  change Stable (fun s : Set α => {x | x ∉ s})
  ac_sync

instance [Rigid α] : Stable (@Singleton.singleton α (Set α) _) := by
  change Stable (fun x : α => {y | y = x})
  ac_sync

instance [Full α] : Stable (@Set.Nonempty α) := by
  change Stable (fun s : Set α => ∃ x, x ∈ s)
  ac_sync

/-! ## Products -/

instance : Rel (α × β) where
  test M x := Sync M (fun i => (x i).1) ∧ Sync M (fun i => (x i).2)
  localize hx e :=
    ⟨hx.1.congr (e.mono fun _ => congrArg Prod.fst),
      hx.2.congr (e.mono fun _ => congrArg Prod.snd)⟩

instance : Stable (@Prod.mk α β) :=
  ⟨fun _ _ hx _ hy => ⟨hx, hy⟩⟩

instance : Stable (@Prod.fst α β) := ⟨fun _ _ hx => hx.1⟩
instance : Stable (@Prod.snd α β) := ⟨fun _ _ hx => hx.2⟩

instance [Discrete α] [Discrete β] : Discrete (α × β) where
  test {M} {x} := by
    change Sync M (fun i => (x i).1) ∧ Sync M (fun i => (x i).2) ↔ _
    rw [discrete_iff, discrete_iff, ← eventually_and]
    exact eventually_congr (.of_forall fun _ => Prod.ext_iff.symm)

instance [Rigid α] [Rigid β] : Rigid (α × β) where
  stable_eq := ⟨fun M x hx y hy => by
    exact (show Sync M (fun i => (x i).1 = (y i).1 ∧ (x i).2 = (y i).2) from by
      ac_sync).equiv fun _ => Prod.ext_iff.symm⟩

instance [Full α] [Full β] : Full (α × β) where
  fill M z := by
    obtain ⟨x, hx, ex⟩ := Full.fill M z.1
    obtain ⟨y, hy, ey⟩ := Full.fill M z.2
    exact ⟨fun i => (x i, y i), ⟨hx, hy⟩, Prod.ext ex ey⟩
  extend M z := by
    obtain ⟨x, hx, ex⟩ := Full.extend M (fun i => (z i).1)
    obtain ⟨y, hy, ey⟩ := Full.extend M (fun i => (z i).2)
    exact ⟨fun i => (x i, y i), ⟨hx, hy⟩,
      (ex.and ey).mono fun _ h => Prod.ext h.1 h.2⟩

/-! ## Sums -/

instance : Rel (α ⊕ β) where
  test M z :=
    (∃ x, Sync M x ∧ ∀ᶠ i in total, z i = .inl (x i)) ∨
    (∃ y, Sync M y ∧ ∀ᶠ i in total, z i = .inr (y i))
  localize h e := by
    rcases h with ⟨x, hx, ex⟩ | ⟨y, hy, ey⟩
    · exact .inl ⟨x, hx, (e.and ex).mono fun _ h => h.1.symm.trans h.2⟩
    · exact .inr ⟨y, hy, (e.and ey).mono fun _ h => h.1.symm.trans h.2⟩

instance : Stable (@Sum.inl α β) :=
  ⟨fun _ x hx => .inl ⟨x, hx, .of_forall fun _ => rfl⟩⟩

instance : Stable (@Sum.inr α β) :=
  ⟨fun _ y hy => .inr ⟨y, hy, .of_forall fun _ => rfl⟩⟩

instance : Stable (@Sum.elim α β γ) :=
  ⟨fun _ f hf g hg _ hz => by
    rcases hz with ⟨x, hx, ex⟩ | ⟨y, hy, ey⟩
    · exact (hf.ap hx).congr (ex.mono fun i e =>
        congrArg (Sum.elim (f i) (g i)) e.symm)
    · exact (hg.ap hy).congr (ey.mono fun i e =>
        congrArg (Sum.elim (f i) (g i)) e.symm)⟩

instance [Rigid α] [Rigid β] : Rigid (α ⊕ β) where
  stable_eq := by
    rw [show @Eq (α ⊕ β) = Sum.elim
      (fun a => Sum.elim (fun b => a = b) (fun _ => False))
      (fun a => Sum.elim (fun _ => False) (fun b => a = b)) by
        funext x y; cases x <;> cases y <;> simp]
    ac_sync

instance [Discrete α] [Discrete β] : Discrete (α ⊕ β) where
  test {M} {z} := by
    constructor
    · rintro (⟨x, hx, ex⟩ | ⟨y, hy, ey⟩)
      · exact (ex.and hx.flat).mono fun _ h => h.1.trans
          ((congrArg _ h.2).trans (total_iff.mp ex).1.symm)
      · exact (ey.and hy.flat).mono fun _ h => h.1.trans
          ((congrArg _ h.2).trans (total_iff.mp ey).1.symm)

    · intro h
      cases e : z none with
      | inl a => exact .inl ⟨_, constant a M, h.mono fun _ hi => hi.trans e⟩
      | inr b => exact .inr ⟨_, constant b M, h.mono fun _ hi => hi.trans e⟩

instance [Full α] [Full β] : Full (α ⊕ β) where
  fill M z := by
    cases z with
    | inl a =>
      obtain ⟨x, hx, rfl⟩ := Full.fill M a
      exact ⟨_, hx.map (@Sum.inl α β), rfl⟩
    | inr b =>
      obtain ⟨y, hy, rfl⟩ := Full.fill M b
      exact ⟨_, hy.map (@Sum.inr α β), rfl⟩
  extend M z := by
    by_cases h : ∀ᶠ i in edge, ∃ a, .inl a = z i
    · obtain ⟨v, hv⟩ := edge_witness h
      obtain ⟨x, hx, ex⟩ := Full.extend M v
      exact ⟨_, hx.map (@Sum.inl α β),
        (ex.and hv).mono fun _ h => (congrArg _ h.1).trans h.2⟩
    · have h' : ∀ᶠ i in edge, ∃ b, .inr b = z i := (edge_not.mpr h).mono fun i => by
        cases z i <;> simp
      obtain ⟨v, hv⟩ := edge_witness h'
      obtain ⟨y, hy, ey⟩ := Full.extend M v
      exact ⟨_, hy.map (@Sum.inr α β),
        (ey.and hv).mono fun _ h => (congrArg _ h.1).trans h.2⟩

/-! ## Option -/

abbrev oEq (δ : Type*) := Equiv.optionEquivSumPUnit.{0} δ

instance : Rel (Option α) := via (oEq α)

instance : Stable (oEq α : Option α → _) := ⟨fun _ _ h => h⟩

instance : Stable (@none α) := ⟨fun M => (constant () M).map (@Sum.inr α Unit)⟩
instance : Stable (@some α) := ⟨fun _ _ h => h.map (@Sum.inl α Unit)⟩

instance [Discrete α] : Discrete (Option α) :=
  discrete_of_injective (oEq α) (oEq α).injective .rfl

instance [Rigid α] : Rigid (Option α) :=
  rigid_of_injective (oEq α) (oEq α).injective (stable _)

instance [Full α] : Full (Option α) := by
  apply full_of_surjective (oEq α).symm (oEq α).symm.surjective
  refine ⟨fun M z h => ?_⟩
  change Sync M (fun i => (oEq α) ((oEq α).symm (z i)))
  simpa

instance : Stable (@Option.elim α β) := by
  rw [show @Option.elim α β = fun x b f =>
    Sum.elim f (fun _ => b) (oEq α x) by
      funext x; cases x <;> rfl]
  ac_sync

instance : Stable (@Option.getD α) := by
  rw [show @Option.getD α = fun x d => x.elim d id by
    funext x; cases x <;> rfl]
  ac_sync

instance : Stable (@Option.map α β) := by
  rw [show @Option.map α β = fun f x => x.elim none (fun a => some (f a)) by
    funext f x; cases x <;> rfl]
  ac_sync

end OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps
