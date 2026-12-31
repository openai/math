module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceTape

/-!
# Meter price bookkeeping
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Set

namespace Board

variable {b c : Board}

lemma finite_Iic (b : Board) : (Iic b).Finite :=
  b.finite.powerset.preimage (f := items) (fun _ _ _ _ => Board.ext)

lemma le_of_step (h : ∀ p ∈ c.items, p.2.parents ⊆ b.items → p ∈ b.items) : c ≤ b := by
  rintro ⟨A,x⟩ hx
  induction x with
  | leaf =>
    apply h _ hx
    dsimp
    rw [Paid.parents]
    exact empty_subset _
  | frag _ _ _ _ _ ih =>
    apply h _ hx
    have := c.closed _ hx
    dsimp at this ⊢
    rw [Paid.parents, range_subset_iff] at this ⊢
    exact fun i => ih i (this i)

@[elab_as_elim]
lemma induction_le {P : (c : Board) → b ≤ c → Prop} (h : b ≤ c)
    (refl : P b le_rfl)
    (step : ∀ (a) (ha : b ≤ a) (p : Item) (_hp : p ∉ a.items)
      (hq : p.2.parents ⊆ a.items), P a ha → P (a.add p hq) (ha.trans (a.le_add p hq))) :
    P c h := by
  let S := {a ∈ Iic c | ∃ ha, P a ha}
  have fs : S.Finite := (finite_Iic c).sep _
  obtain ⟨a,⟨hac,ha,pa⟩,max⟩ := fs.exists_maximal ⟨b,h,le_rfl,refl⟩
  obtain rfl : c = a := by
    refine le_antisymm (le_of_step ?_) hac
    intro p hp hq
    by_contra hn
    have hm : a.add p hq ∈ S :=
      ⟨show _ ≤ _ from insert_subset hp hac,_,step a ha p hn hq pa⟩
    exact hn (max hm (a.le_add p hq) (mem_insert _ _))
  exact pa

end Board

variable {A : AL} {B : Bank} {h : ℝ} {b c : Board}

lemma rear_mono (hc : b ≤ c) : rear B b h ⊆ rear B c h := by
  rintro _ ⟨p,hp,ht⟩
  exact ⟨p,hc hp,ht⟩

lemma rear_bot : rear B ⊥ h = ∅ := by simp [rear, Board.items_bot]

lemma rear_sup : rear B (b ⊔ c) h = rear B b h ∪ rear B c h := by
  ext
  simp only [rear, Board.items_sup, mem_ofPred_eq, mem_union, or_and_right, exists_or]

lemma rear_add {p : Item} {hp} :
    rear B (b.add p hp) h = {t | t ∈ p.2.rear B h} ∪ rear B b h := by
  ext
  simp only [rear, Board.items_add, mem_ofPred_eq, mem_insert_iff, mem_union, or_and_right,
    exists_or, exists_eq_left]

lemma Board.eval_read {x : Paid A} (hx : ⟨A,x⟩ ∈ b.items) : ReadsOnly b.slots x.eval :=
  ReadsOnly.eval (Board.mem_slots.mpr hx)

lemma Board.port_read {n : ℕ} {α : Fin n → AL} {ps : ∀ i, Paid (α i)}
    {port : (∀ i, α i) → A} {s ne}
    (hp : (Paid.frag s A ps port ne).parents ⊆ b.items) :
    ReadsOnly b.slots (fun ω => port (fun i => (ps i).eval ω)) := by
  rw [Paid.parents] at hp
  have ha := ReadsOnly.pi (F := fun ω i => (ps i).eval ω)
    (fun i => Board.eval_read (hp (mem_range_self i)))
  exact ha.map port

lemma rear_reads : ∀ t ∈ rear B b h, ReadsOnly b.slots t.f := by
  rintro t ⟨⟨A,x⟩,hx,ht⟩
  have he := Board.eval_read hx
  change t ∈ x.rear B h at ht
  cases x with
  | leaf =>
    rw [Paid.rear, List.mem_singleton] at ht
    subst t
    exact he
  | frag =>
    rw [Paid.rear, List.mem_cons, List.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact he
    · exact (Board.port_read (b.closed _ hx)).map₂ he (· - ·)

def itemCap (B : Bank) (h δ : ℝ) (p : Item) : ℝ :=
  ((p.2.rear B h).map (fun t => cap δ t.r)).sum

lemma base_eq {δ} : base B b h δ = ∑ p ∈ b.finite.toFinset, itemCap B h δ p := rfl

lemma base_bot {δ} : base B ⊥ h δ = 0 := by
  rw [base_eq, show (⊥ : Board).finite.toFinset = ∅ by ext; simp [Board.items_bot],
    Finset.sum_empty]

lemma base_add {δ} {p : Item} {hp} (hn : p ∉ b.items) :
    base B (b.add p hp) h δ = base B b h δ + itemCap B h δ p := by
  classical
  have e : (b.add p hp).finite.toFinset = insert p b.finite.toFinset := by
    ext; simp [Board.items_add]
  rw [base_eq, e, Finset.sum_insert (by simpa using hn), add_comm, base_eq]

lemma base_sup {δ} (hd : Disjoint b.slots c.slots) :
    base B (b ⊔ c) h δ = base B b h δ + base B c h δ := by
  classical
  have e : (b ⊔ c).finite.toFinset = b.finite.toFinset ∪ c.finite.toFinset := by
    ext; simp [Board.items_sup]
  rw [base_eq, e, base_eq, base_eq, Finset.sum_union]
  rw [Finset.disjoint_left]
  simp only [Finite.mem_toFinset]
  exact fun _ hb hc => disjoint_left.mp hd (Board.mem_slots.mpr hb) (Board.mem_slots.mpr hc)

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
