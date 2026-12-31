module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Subst

/-!
# Fresh positions and disjoint columns
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow
open Cardinal

universe u v

namespace Place
variable {I J K : Type u} {T : Type*}
variable {κ : Cardinal.{u}}

theorem le_mk_avoiding (hκ : ℵ₀ ≤ κ) (b : J → T)
    (hb : ∀ t, κ ≤ #{j | b j = t}) (s : Set J) (hs : #s < κ) (t : T) :
    κ ≤ #{j | b j = t ∧ j ∉ s} := by
  let A : Set J := {j | b j = t ∧ j ∉ s}
  have h : {j | b j = t} ⊆ A ∪ s :=
    fun j hj => (em (j ∈ s)).elim Or.inr (fun h => Or.inl ⟨hj,h⟩)
  have hle : κ ≤ #(A ∪ s : Set J) := (hb t).trans (mk_subtype_mono fun _ hi => h hi)
  by_contra! hlt
  exact not_lt_of_ge (hle.trans (mk_union_le A s)) (add_lt_of_lt hκ hlt hs)

/-- Place all labels in avoiding positions. -/
theorem exists_avoiding (a : I → T) (b : J → T)
    (hκ : ℵ₀ ≤ κ) (hi : #I ≤ κ) (hb : ∀ t, κ ≤ #{j | b j = t})
    (s : Set J) (hs : #s < κ) :
    ∃ p : Place a b, ∀ i, p i ∉ s := by
  let c (j : {j // j ∉ s}) := b j
  have hc (t : T) : #I ≤ #{j | c j = t} := by
    refine (hi.trans (le_mk_avoiding hκ b hb s hs t)).trans ?_
    rw [le_def]
    refine ⟨⟨fun x => ⟨⟨x.1,x.2.2⟩,x.2.1⟩,?_⟩⟩
    intro x y h
    exact Subtype.ext (congrArg (fun z => z.1.1) h)
  obtain ⟨p⟩ := nonempty_of_large a c hc
  exact ⟨⟨⟨fun i => (p i).1, Subtype.val_injective.comp p.injective⟩, p.keeps⟩,
    fun i => (p i).2⟩

theorem exists_row (hκ : ℵ₀ ≤ κ) (b : J → T)
    (hb : ∀ t, κ ≤ #{j | b j = t}) (s : Set J) (hs : #s < κ) (t : T) :
    ∃ j, b j = t ∧ j ∉ s := by
  have hm : 0 < #{j | b j = t ∧ j ∉ s} :=
    lt_of_lt_of_le (lt_of_lt_of_le aleph0_pos hκ) (le_mk_avoiding hκ b hb s hs t)
  exact mk_set_ne_zero_iff.mp hm.ne'

/-- Extend a partial placement, if the target has room disjoint from
the partial placement for an auxiliary placement. -/
theorem extend_of_disjoint {a : I → T} {b : J → T} {s : Set I}
    (p : Place (fun x : s => a x) b) (q : Place a b)
    (h : ∀ x y, p x ≠ q y) :
    ∃ r : Place a b, (∀ x : s, r x = p x) ∧ (∀ x ∉ s, r x = q x) := by
  classical
  let f i := if hi : i ∈ s then p ⟨i,hi⟩ else q i
  have hf : Function.Injective f := by
    intro x y e
    unfold f at e
    split_ifs at e
    · exact congrArg Subtype.val (p.injective e)
    · exact (h _ _ e).elim
    · exact (h _ _ e.symm).elim
    · exact q.injective e
  have lab i : b (f i) = a i := by
    unfold f
    split
    · exact p.label _
    · exact q.label _
  refine ⟨⟨⟨f,hf⟩,lab⟩,fun x => ?_,fun x hx => ?_⟩
  · change f x = _
    simp only [f, dite_eq_left x.2, Subtype.coe_eta]
  · exact dite_eq_right hx

/-- Disjoint columns. The index type may be in a smaller universe. -/
theorem columns_avoiding {ι : Type v} (a : I → T)
    (hκ : ℵ₀ ≤ κ) (hi : #I ≤ κ) (ha : ∀ t, κ ≤ #{i | a i = t})
    (hι : lift.{u} #ι ≤ lift.{v} κ) (s : Set I) (hs : #s < κ) :
    ∃ c : ι → Place a a,
      (∀ j i, c j i ∉ s) ∧ ∀ {j k}, j ≠ k → ∀ x y, c j x ≠ c k y := by
  obtain ⟨e⟩ : Nonempty (ι ↪ κ.out) := by
    rw [← lift_mk_le']
    simpa only [mk_out] using hι
  have hprod : #(κ.out × I) ≤ κ := by
    rw [mk_prod, mk_out, lift_id, lift_id]
    exact mul_le_of_le hκ le_rfl hi
  obtain ⟨p,hp⟩ := exists_avoiding (a ∘ Prod.snd) a hκ hprod ha s hs
  let c (j : ι) : Place a a :=
    ⟨⟨fun x => p (e j,x), fun _ _ h => congrArg Prod.snd (p.injective h)⟩,
      fun x => p.label (e j,x)⟩
  exact ⟨c, fun j i => hp (e j,i), fun h x y he => h
    (e.injective (congrArg Prod.fst (p.injective he)))⟩

end Place

variable {W k : Type u} [CommRing k] {P : Pool W}
variable {M : Type u} {m : M → Model k P}

namespace Pool

theorem aleph0_le (P : Pool W) : ℵ₀ ≤ P.κ := aleph0_le_continuum.trans P.large.le

theorem pos (P : Pool W) : 0 < P.κ := aleph0_pos.trans_le P.aleph0_le

theorem finite_small (s : Finset P.I) : #(s : Set P.I) < P.κ :=
  (lt_aleph0_of_finite _).trans_le P.aleph0_le

theorem fresh (P : Pool W) (s : Set P.I) (hs : #s < P.κ) (w : W) :
    ∃ i, P.wire i = w ∧ i ∉ s :=
  Place.exists_row P.aleph0_le _ (fun t => (P.fiber t).ge) s hs w

theorem fresh_finset (P : Pool W) (s : Finset P.I) (w : W) :
    ∃ i, P.wire i = w ∧ i ∉ s :=
  P.fresh _ (finite_small s) w

end Pool

namespace Stage

variable (B : Stage m)

theorem fresh (s : Set P.I) (hs : #s < P.κ) (t : Token m) :
    ∃ i, B.color i = t ∧ i ∉ s :=
  Place.exists_row P.aleph0_le _ (fun t => (B.full t).ge) s hs t

theorem fresh_finset (s : Finset P.I) (t : Token m) : ∃ i, B.color i = t ∧ i ∉ s :=
  B.fresh _ (Pool.finite_small s) t


theorem row_avoiding (s : Set P.I) (hs : #s < P.κ) :
    ∃ p : B.Rows, ∀ i, p i ∉ s :=
  Place.exists_avoiding _ _ P.aleph0_le P.size (fun t => (B.full t).ge) s hs

theorem columns_avoiding {ι : Type v} (hι : lift.{u} #ι ≤ lift.{v} P.κ)
    (s : Set P.I) (hs : #s < P.κ) :
    ∃ c : ι → B.Rows,
      (∀ j i, c j i ∉ s) ∧ ∀ {j k}, j ≠ k → ∀ x y, c j x ≠ c k y :=
  Place.columns_avoiding _ P.aleph0_le P.size (fun t => (B.full t).ge) hι s hs

theorem nat_columns :
    ∃ c : ℕ → B.Rows, ∀ {j k}, j ≠ k → ∀ x y, c j x ≠ c k y := by
  have hn : lift.{u} #ℕ ≤ lift.{0} P.κ := by simpa using P.aleph0_le
  obtain ⟨c,_,hc⟩ := B.columns_avoiding hn ∅ (by simpa using P.pos)
  exact ⟨c,hc⟩

theorem disjoint_columns :
    ∃ p q : B.Rows, ∀ x y, p x ≠ q y := by
  obtain ⟨c,hc⟩ := B.nat_columns
  exact ⟨c 0,c 1,hc (by decide)⟩

end Stage
end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow
