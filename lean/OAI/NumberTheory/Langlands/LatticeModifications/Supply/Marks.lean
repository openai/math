module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Lane.Cell

/-!
# Bank stock and scheduling

Comparing any two regular markers through a common low bank.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

namespace Marker

variable {m : Marker} {F : Face}

def copy (m : Marker) (i : ℕ) : Marker := {m with idx := i}

theorem fits_iff : m.word.Fits F ↔ ∀ s ∈ m.slots, (s,m.name s) ∈ F := by
  constructor
  · exact fun h _ i => h.2 _ (token_mem i) _ _ rfl
  · intro h
    constructor <;> intro _ t <;> obtain ⟨_,i,rfl⟩ := mem_word.mp t
    · exact Face.slot_mem (h _ i)
    · rintro _ _ ⟨⟩; exact h _ i

theorem For.copy (a : m.For F) (i) : (m.copy i).For F :=
  ⟨a.1,a.2.1,fits_iff.mpr ((fits_iff (m:=m)).mp a.2.2)⟩

theorem plain (m : Marker) : m.word.Plain := by
  intro _ t
  obtain ⟨_,_,rfl⟩ := mem_word.mp t
  intro _ h; cases h

end Marker

namespace Bank

variable (b : Bank)

theorem slots (j) : (b.mark j).slots = b.template.slots := rfl
theorem score (j K) : (b.mark j).score K = b.template.score K := rfl

variable {b} {t : Token} {F : Face}

theorem mem_union : t ∈ b.union ↔ ∃ j, t ∈ b.word j := by simp [union]

theorem subset (b : Bank) (j) : b.word j ⊆ b.union :=
  fun _ h => mem_union.mpr ⟨_,h⟩

theorem union_subset {A : Tokens} (a : ∀ j, b.word j ⊆ A) : b.union ⊆ A :=
  fun _ h => (mem_union.mp h).elim fun j t => a j t

theorem addr (h : t ∈ b.union) : t.addr = b.template.addr := by
  obtain ⟨j,t⟩ := mem_union.mp h
  exact Marker.addr_of_mem (m:=b.mark j) t

theorem score_of_mem (K) (h : t ∈ b.union) : K.score t = b.template.score K := by
  obtain ⟨j,t⟩ := mem_union.mp h
  exact Marker.score_of_mem (m:=b.mark j) K t

set_option backward.isDefEq.respectTransparency.types false in
theorem width (b : Bank) : b.union.width = 0 := by
  ext; refine Finset.sum_eq_zero fun _ t => ?_
  obtain ⟨_,t⟩ := mem_union.mp t
  obtain ⟨_,_,rfl⟩ := Marker.mem_word.mp t
  simp [Token.width,Marker.token]

theorem fits (a : b.template.word.Fits F) : b.union.Fits F := by
  have e (j) : (b.word j).Fits F :=
    Marker.fits_iff.mpr ((Marker.fits_iff (m:=b.template)).mp a)
  constructor <;> intro _ t <;> obtain ⟨j,t⟩ := mem_union.mp t
  · exact (e j).1 _ t
  · exact (e j).2 _ t

theorem regular (a : b.template.low = false) : b.union.Regular := by
  intro _ t
  obtain ⟨j,t⟩ := mem_union.mp t
  exact (b.mark j).regular a _ t

theorem plain (b : Bank) : b.union.Plain := by
  intro _ t
  obtain ⟨j,t⟩ := mem_union.mp t
  exact (b.mark j).plain _ t

theorem disjoint {j k} (n : j ≠ k) : Disjoint (b.word j) (b.word k) :=
  Finset.disjoint_left.mpr fun _ t u => by
    obtain ⟨_,_,rfl⟩ := Marker.mem_word.mp t
    obtain ⟨_,_,e⟩ := Marker.mem_word.mp u
    exact n (Fin.ext (congrArg Token.idx e.symm))

theorem union_subset_of_le {n n'} (m : Marker) (h : n ≤ n') :
    union ⟨n,m⟩ ⊆ union ⟨n',m⟩ :=
  union_subset fun j => subset ⟨n',m⟩ (Fin.castLE h j)

end Bank

namespace Marker

variable {m : Marker} {K : Kit} {A : Tokens}

theorem bank_score (m : Marker) :
    m.bank.template.score K = toLex (K.key m.addr,1) := rfl

theorem bank_before_word (l : m.low = false) : K.Before m.bank.union m.word :=
  fun _ t _ s => by
    rw [Marker.score_of_mem _ s,Bank.score_of_mem _ t,bank_score,score,l]
    exact Prod.Lex.right _ (by decide)

theorem bank_disjoint (m : Marker) (a : A.Regular) : Disjoint A m.bank.union :=
  Finset.disjoint_left.mpr fun _ t s => by
    obtain ⟨_,s⟩ := Bank.mem_union.mp s
    obtain ⟨_,_,rfl⟩ := mem_word.mp s
    exact a _ t _ rfl

theorem before_bank (a : A.Regular) (h : K.Before A m.word) : K.Before A m.bank.union := by
  intro t tA s sb
  rw [Bank.score_of_mem _ sb,bank_score]
  obtain ⟨_,s⟩ := Bank.mem_union.mp sb
  obtain ⟨_,i,-⟩ := mem_word.mp s
  have p : K.score t < toLex (K.key m.addr,2) :=
    lt_of_lt_of_le (h _ tA _ (m.token_mem i)) (by
      rw [score_of_mem _ (m.token_mem i),score]
      cases m.low
      · exact le_rfl
      · exact Prod.Lex.right _ (by decide))
  unfold Kit.score at *
  rw [Prod.Lex.lt_iff] at p ⊢
  rcases p with p|⟨e,p⟩
  · exact .inl p
  · refine .inr ⟨e,?_⟩
    dsimp at p ⊢
    cases k : t.kind with
    | mark n d =>
      cases d
      · simp [k] at p
      · exact (a _ tA _ k).elim
    | _ => exact Nat.zero_lt_one

theorem bank_stock (k : K.LowMarks) (l : m.low = false) (h : m.word ⊆ K.tokens) :
    m.bank.union ⊆ K.tokens :=
  Bank.union_subset fun j _ t => by
    obtain ⟨s,i,rfl⟩ := mem_word.mp t
    exact k m.addr s (m.name s) m.idx (by
      simpa [token,l] using h (m.token_mem i)) j j.isLt

/-- Earlier marker (by kit score). -/
def earlier (K : Kit) (m n : Marker) : Marker :=
  if m.score K ≤ n.score K then m else n

theorem earlier_cases (K : Kit) (m n : Marker) :
    earlier K m n = m ∨ earlier K m n = n := by
  unfold earlier; split; exact .inl rfl; exact .inr rfl

theorem earlier_left (K : Kit) (m n : Marker) : (earlier K m n).score K ≤ m.score K := by
  unfold earlier; split; exact le_rfl; exact le_of_not_ge ‹_›

theorem earlier_right (K : Kit) (m n : Marker) : (earlier K m n).score K ≤ n.score K := by
  unfold earlier; split; assumption; exact le_rfl

end Marker
end OAI.NumberTheory.Langlands.LatticeModifications.Supply
