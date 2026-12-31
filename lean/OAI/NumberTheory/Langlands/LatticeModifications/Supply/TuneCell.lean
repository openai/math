module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.DeckStock
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Lane.Cell

/-!
# Tunes and reprinting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply


open Filter

variable {I : Type} {U : UFrame I} {F : Face}

/-- Design number is monotone in speed, every token in a lane
providing all palette colors. -/
structure Kit.Tuned (K : Kit) (F : Face) : Prop where
  num {x y} : x ∈ K.tokens → y ∈ K.tokens → K.score x ≤ K.score y → x.addr.n ≤ y.addr.n
  all {x} : x ∈ K.tokens → ∃ l, K.Has F l ∧ l.Listed x

namespace Deck

theorem Valid.tuned {D : Deck U} (v : D.Valid) (c : D.Covers F) :
    ∀ᶠ i in U.f, (D.kit i).Tuned F := by
  filter_upwards [v.focus] with i f
  constructor
  · intro x y xk yk e
    obtain ⟨_,a,l⟩ := tokens_iff.mp xk
    obtain ⟨_,b,m⟩ := tokens_iff.mp yk
    rw [l.n,m.n]
    have h : (D.kit i).key x.addr ≤ (D.kit i).key y.addr :=
      (Prod.Lex.toLex_le_toLex.mp e).elim le_of_lt fun w => w.1.le
    rw [v.listed_key a l,v.listed_key b m,speedKey.le_iff_le] at h
    rcases Prod.Lex.toLex_le_toLex.mp h with h|h
    · rcases v.chain _ a _ b with g|g
      · exact ((f.cmp a b).mp g).1
      · exact False.elim ((not_le_of_gt h) ((f.cmp b a).mp g).2.1)
    · exact (Prod.Lex.toLex_le_toLex.mp h.2).elim le_of_lt fun w => w.1.le
  · intro _ k
    obtain ⟨_,a,l⟩ := tokens_iff.mp k
    exact ⟨_,D.has c a i,l⟩

end Deck


variable {K : Kit} {A : Tokens} {m : Marker}

theorem Kit.Tuned.reprint (h : K.Tuned F)
    (k : A ⊆ K.tokens) (p : K.Marked A m) (nm : m.word.Nonempty)
    (nn : 0 ≤ A.width) (s : F.supports A.width) (b : ∀ c, A.width c ≤ m.addr.n) :
    ∃ X : Tokens, X ⊆ K.tokens ∧ X.Steps ∧ X.Fits F ∧ (∀ t ∈ X, t.addr = m.addr) ∧
      K.Before X m.word ∧ X.width = A.width := by
  obtain ⟨t, tm⟩ := nm
  have a := Marker.addr_of_mem tm
  obtain ⟨l,has,e⟩ := h.all (k (p.subset tm))
  let X := l.bar t.addr.batch t.addr.role 0 A.width
  have z : X ⊆ l.cell t.addr.batch t.addr.role := Lane.bar_subset fun c => by
    refine (b c).trans ?_
    rw [←a,e.n,Lane.capacity,Nat.cast_le]
    omega
  have u : ∀ r ∈ X, r.addr = m.addr := fun _ r =>
    (Lane.cell_addr (z r)).trans ((Lane.cell_addr e.cell).symm.trans a)
  have g : ∀ r ∈ A, r.addr.n ≤ l.n := by
    intro r rA
    rw [←e.n]
    by_cases w : r ∈ m.word
    · rw [Marker.addr_of_mem w,a]
    · exact h.num (k rA) (k (p.subset tm))
        (p.before _ (Finset.mem_sdiff.mpr ⟨rA,w⟩) _ tm).le
  have xs : X.Steps := Lane.bar_steps
  refine ⟨_,?_,xs,?_,u,?_,?_⟩
  · exact fun _ r => has.1 (Finset.mem_biUnion.mpr
      ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le e.batch),Finset.mem_biUnion.mpr
        ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le e.role),z r⟩⟩)
  · exact Lane.bar_fits fun c n => (s c (fun w => n (Face.slot_mem w))).symm
  · refine before_word fun r w => ?_
    obtain ⟨_,step⟩ := xs _ w
    rw [Kit.score,Marker.score,u _ w,step]
    refine Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,?_⟩)
    change 0 < if m.low then 1 else (2 : ℕ)
    split <;> decide
  · unfold X
    rw [Lane.width_bar le_rfl nn (fun _ => Aligned.zero _)
      (Aligned.width g) (by rw [sub_zero]; exact s.mono has.2), sub_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
