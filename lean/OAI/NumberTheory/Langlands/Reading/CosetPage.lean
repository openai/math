module

public import OAI.NumberTheory.Langlands.Reading.Coset

/-!
# Two subgroup chains

The common-page lemma on words in finite abelian groups. For the exact
case (actual subgroups) a short induction suffices. Choose an outer digit
from quotient by some coatom. We can arrange that every member of either
chain either lies in the coatom or contains all our chosen representatives.
We recurse inside the coatom. This construction ensures a monotone
assignment of digit sets even across the two chains.
-/

namespace OAI.NumberTheory.Langlands.Reading

variable {G : Type} [AddCommGroup G]

/-- Choose one outer digit: subgroup `H`, together with lifts of cosets
which sit in all members of both chains not contained in `H`. -/
private theorem cut [Finite G] [Nontrivial G]
    {A B : Set (AddSubgroup G)} (ha : IsChain (· ≤ ·) A) (hb : IsChain (· ≤ ·) B) :
    ∃ (H : AddSubgroup G) (f : G ⧸ H → G), H < ⊤ ∧
      (∀ i, (f i : G ⧸ H) = i) ∧
      ∀ K ∈ A ∪ B, ¬ K ≤ H → ∀ i, f i ∈ K := by
  have : Finite (AddSubgroup G) := Finite.of_injective _ (SetLike.coe_injective)
  have ha' := ha.insert (a := ⊥) (fun _ _ _ ↦ .inl bot_le)
  have hb' := hb.insert (a := ⊤) (fun _ _ _ ↦ .inr le_top)
  obtain ⟨M, ⟨ma, mt⟩, mmax⟩ := Set.Finite.exists_maximalFor id
    {M | M ∈ insert ⊥ A ∧ M < ⊤} (Set.toFinite _) ⟨⊥, Set.mem_insert .., bot_lt_top⟩
  obtain ⟨H, hH, mh⟩ := (eq_top_or_exists_le_coatom M).resolve_left mt.ne
  obtain ⟨N, ⟨nb, nh⟩, nmin⟩ := Set.Finite.exists_minimalFor id
    {N | N ∈ insert ⊤ B ∧ ¬ N ≤ H} (Set.toFinite _)
      ⟨⊤, Set.mem_insert .., hH.lt_top.not_ge⟩
  have eq : H ⊔ N = ⊤ := hH.2 _ <| ⟨le_sup_left, fun h ↦ nh (le_sup_right.trans h)⟩
  have lifts (i : G ⧸ H) : ∃ y ∈ N, (y : G ⧸ H) = i := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H i
    obtain ⟨z, zh, y, yn, rfl⟩ := AddSubgroup.mem_sup.mp (show x ∈ H ⊔ N from eq.symm ▸ trivial)
    exact ⟨y, yn, (QuotientAddGroup.eq_iff_sub_mem.mpr (by rwa [add_sub_cancel_right])).symm⟩
  choose f fn fi using lifts
  refine ⟨H, f, hH.lt_top, fi, ?_⟩
  rintro K (ka | kb) kh i
  · rcases eq_or_lt_of_le (le_top (a := K)) with rfl | kt
    · trivial
    · have ka' : K ∈ insert ⊥ A := Set.mem_insert_of_mem _ ka
      have km : K ≤ M := (ha'.total ka' ma).elim id (mmax ⟨ka', kt⟩)
      exact (kh (km.trans mh)).elim
  · have kb' : K ∈ insert ⊤ B := Set.mem_insert_of_mem _ kb
    have nk : N ≤ K := (hb'.total nb kb').elim id (nmin ⟨kb', kh⟩)
    exact nk (fn i)

private theorem split_coset {H : AddSubgroup G} {f : G ⧸ H → G}
    (hf : ∀ i, (f i : G ⧸ H) = i) :
    ∃ e : G ≃ (G ⧸ H) × H,
      ∀ (K : AddSubgroup G), (¬ K ≤ H → ∀ i, f i ∈ K) → ∀ x y,
        x - y ∈ K ↔
          (K ≤ H → (e x).1 = (e y).1) ∧ (e x).2 - (e y).2 ∈ K.addSubgroupOf H := by
  let g (p : (G ⧸ H) × H) := f p.1 + p.2
  have coset (p) : (g p : G ⧸ H) = p.1 := by
    rw [← hf p.1]
    rw [QuotientAddGroup.eq_iff_sub_mem]
    unfold g
    rw [add_sub_cancel_left]
    exact p.2.property
  have bij : Function.Bijective g := by
    constructor
    · intro p q e
      have k : p.1 = q.1 := by rw [← coset, ← coset, e]
      unfold g at e
      rw [k] at e
      exact Prod.ext k (Subtype.ext (add_left_cancel e))
    · intro x
      have hx : x - f x ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp (hf x).symm
      exact ⟨(x, ⟨_, hx⟩), add_sub_cancel ..⟩
  let e := Equiv.ofBijective g bij
  refine ⟨e.symm, fun K kf x y ↦ ?_⟩
  obtain ⟨p, rfl⟩ := e.surjective x
  obtain ⟨q, rfl⟩ := e.surjective y
  rw [e.symm_apply_apply, e.symm_apply_apply]
  have rest (h : K ≤ H → p.1 = q.1) :
      (e p - e q ∈ K) ↔ p.2 - q.2 ∈ K.addSubgroupOf H := by
    have m : f p.1 - f q.1 ∈ K := by
      by_cases kh : K ≤ H
      · rw [h kh, sub_self]; exact K.zero_mem
      · exact K.sub_mem (kf kh _) (kf kh _)
    change g p - g q ∈ K ↔ (p.2 : G) - q.2 ∈ K
    unfold g
    rw [add_sub_add_comm, K.add_mem_cancel_left m]
  constructor
  · intro h
    have k (kh : K ≤ H) : p.1 = q.1 := by
      rw [← coset, ← coset]
      exact QuotientAddGroup.eq_iff_sub_mem.mpr (kh h)
    exact ⟨k, (rest k).mp h⟩
  · rintro ⟨k, m⟩
    exact (rest k).mpr m

private theorem page_of_same {ι : Type} (p : Page G ι) (K : AddSubgroup G) (s : Set ι) :
    p.part s = (coset K).part ↔
      ∀ x y, (∀ j ∈ s, p.enc x j = p.enc y j) ↔ x - y ∈ K := by
  have iff (x y : G) : (p.part s).same x y ↔ (∀ j ∈ s, p.enc x j = p.enc y j) := by
    change (fun j : s ↦ p.enc x j.val) = (fun j : s ↦ p.enc y j.val) ↔ _
    rw [funext_iff, Subtype.forall]
  constructor
  · intro h x y
    rw [← iff, h, coset_same]
  · intro h
    refine Setoid.ext fun x y ↦ ?_
    change (p.part s).same x y ↔ (coset K).part.same x y
    rw [iff, h, coset_same]

/-- Two arbitrary subgroup chains can be displayed exactly on a common page. -/
public theorem exists_coset_page [Finite G] (A B : Set (AddSubgroup G))
    (ha : IsChain (· ≤ ·) A) (hb : IsChain (· ≤ ·) B) :
    ∃ (ι : Type) (_ : Fintype ι) (p : Page G ι) (vis : AddSubgroup G → Set ι),
      Antitone vis ∧ vis ⊥ = Set.univ ∧ vis ⊤ = ∅ ∧
      ∀ K ∈ A ∪ B, p.part (vis K) = (coset K).part := by
  induction n : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ _ ih =>
  cases subsingleton_or_nontrivial G
  · let p : Page G Empty :=
      ⟨fun _ ↦ Unit, .ofBijective (fun _ _ ↦ ()) ⟨fun _ _ _ ↦ Subsingleton.elim ..,
        fun _ ↦ ⟨0, Subsingleton.elim ..⟩⟩⟩
    refine ⟨Empty, inferInstance, p, fun _ ↦ ∅, antitone_const, Set.ext isEmptyElim,
      rfl, fun K _ ↦ (page_of_same ..).mpr ?_⟩
    intro x y
    rw [Subsingleton.elim x y, sub_self]
    exact iff_of_true (fun _ _ ↦ rfl) K.zero_mem
  obtain ⟨H, f, ht, hf, hm⟩ := cut ha hb
  obtain ⟨e, split⟩ := split_coset hf
  have card : Nat.card H < Nat.card G := by
    rw [show Nat.card H = (H : Set G).ncard from Nat.card_coe_set_eq _,
      ← Set.ncard_univ]
    exact Set.ncard_lt_ncard ht
  let t (K : AddSubgroup G) := K.addSubgroupOf H
  have tm (K L) (hl : K ≤ L) : t K ≤ t L := fun _ h ↦ hl h
  obtain ⟨ι, inst, p, v, anti, bot, top, hpage⟩ := ih _ (card.trans_eq n) _ _
    (ha.image_of_map_rel _ _ _ tm) (hb.image_of_map_rel _ _ _ tm) rfl
  let Letter (i : Option ι) := i.elim (G ⧸ H) p.Letter
  let q : Page G (Option ι) := ⟨Letter, (e.trans ((Equiv.refl _).prodCongr p.enc)).trans
    (Equiv.piOptionEquivProd (β := Letter)).symm⟩
  let vis (K : AddSubgroup G) := {i : Option ι | i.elim (K ≤ H) (· ∈ v (t K))}
  refine ⟨_, inferInstance, q, vis, ?_, ?_, ?_, fun K k ↦ ?_⟩
  · intro K L kl i hi
    cases i with
    | none => exact kl.trans hi
    | some i => exact anti (tm _ _ kl) hi
  · apply Set.eq_univ_of_forall
    rintro (_ | i)
    · exact (bot_le : ⊥ ≤ H)
    · change i ∈ v (AddSubgroup.addSubgroupOf ⊥ H)
      rw [AddSubgroup.bot_addSubgroupOf, bot]; trivial
  · apply Set.eq_empty_of_forall_notMem
    rintro (_ | i)
    · exact ht.not_ge
    · change i ∉ v (AddSubgroup.addSubgroupOf ⊤ H)
      rw [AddSubgroup.top_addSubgroupOf, top]; exact id
  · apply (page_of_same ..).mpr
    have tk : t K ∈ t '' A ∪ t '' B := by rw [← Set.image_union]; exact ⟨K, k, rfl⟩
    intro x y
    rw [split K (hm K k), ← (page_of_same ..).mp (hpage (t K) tk)]
    constructor
    · exact fun h ↦ ⟨h none, fun i ↦ h (some i)⟩
    · rintro ⟨h1, h2⟩ (_ | i)
      · exact h1
      · exact h2 i

end OAI.NumberTheory.Langlands.Reading
