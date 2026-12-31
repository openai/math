module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Cart
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Anchor
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Roll
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-! # Clearance geometry in two steps

We can realize each receipt separately as a credit (later: active *last*).
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure
open PIT Supply Filter

variable {I : Type} {M : Machine I}
variable {s : PIT.Station I} {w : Qty} {m : I → Supply.Marker} {slots : Finset ℕ}
variable {A B : I → Tokens}
variable {r : ∀ i, Slip M i}

/-- Insertion-ready. -/
structure Drop (s : PIT.Station I) (m : I → Supply.Marker)
    (D C : I → Tokens) {E} (g : Coins M E) : Prop where
  fits : Fits s D m E
  credit : Credit s g
  join : ∀ᶠ i in s.U.f, D i ∪ E i = C i

abbrev roots (r : ∀ i, Slip M i) := fun i => (r i).root
abbrev fees (r : ∀ i, Slip M i) := fun i => (r i).fee

theorem ticket_cat {i : I} {X : Tokens} {u : Slip M i} (h : u.Valid X) :
    CatWords u.root u.rest X := by
  rw [h.rest]
  exact ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h.principal.subset⟩

private theorem rootsDrop (adj : s.Adjusted)
    (mark : Mark s w (crowd A B) m) (sp : RoleSpare s.U (crowd A B))
    (fresh : ∀ᶠ i in s.U.f, Disjoint (A i) (B i)) (auth : Auth s A r) :
    Mark s w (crowd (roots r) B) m ∧
      RoleSpare s.U (crowd (roots r) B) ∧
      Drop s m (crowd (roots r) B) (crowd A B) (fees r) := by
  have cat : ∀ᶠ i in s.U.f,
      CatWords (crowd (roots r) B i) (r i).rest (crowd A B i) := by
    filter_upwards [fresh, auth] with i d h
    have e := ticket_cat h
    refine ⟨Finset.disjoint_union_left.mpr ⟨e.disj, d.symm.mono_right e.right⟩, ?_⟩
    simp only [crowd, roots]
    rw [Finset.union_right_comm, e.eq]
  have sub := cat.mono fun i h => h.left
  have sp' := sp.mono sub
  have marked : ∀ᶠ i in s.U.f, (m i).word ⊆ crowd (roots r) B i := by
    filter_upwards [mark.marked, auth] with i z h t a
    rcases Finset.mem_union.mp (z.1.subset a) with x|y
    · refine Finset.mem_union_left _ ?_
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp a
      exact h.principal.marks _ x _ _ rfl
    · exact Finset.mem_union_right _ y
  have cred := auth.credit (mark.allowed.mono (.of_forall fun _ => Finset.subset_union_left))
    (sp.mono (.of_forall fun _ => Finset.subset_union_left))
  refine ⟨⟨mark.white, mark.width.congr_width ?_, mark.allowed.mono sub, ?_, mark.gate, adj.trim _ sp'⟩,
    sp', ⟨⟨cat.mono fun _ h => h.disj, ?_⟩, cred, cat.mono fun _ h => h.eq⟩⟩
  · filter_upwards [cat, cred.zero] with i e z
    rw [←e.eq, Tokens.width_union e.disj, z, add_zero]
  · filter_upwards [mark.marked, sub, marked] with i z a b
    exact ⟨z.1.mono a b,z.2⟩
  · filter_upwards [cat, mark.marked, marked] with i e z t a ha
    exact z.1.before _ (Finset.mem_sdiff.mpr
      ⟨e.right ha,fun h => Finset.disjoint_left.mp e.disj (t h) ha⟩)

theorem Intent.active (h : Intent s w slots A B m) (adj : s.Adjusted)
    (auth : Auth s A r) :
    Intent s w slots (roots r) B m ∧ Drop s m (crowd (roots r) B) (crowd A B) (fees r) := by
  obtain ⟨mark,sp,d⟩ := rootsDrop adj h.mark h.spare
    (h.alloc.mono fun _ z => z.disjoint) auth
  refine ⟨⟨mark,sp,h.high,?_⟩,d⟩
  exact (h.alloc.and auth).mono fun _ ⟨x,y⟩ => x.mono y.principal.subset le_rfl

theorem Intent.passive (h : Intent s w slots A B m) (adj : s.Adjusted)
    (auth : Auth s B r) :
    Intent s w slots A (roots r) m ∧ Drop s m (crowd A (roots r)) (crowd A B) (fees r) := by
  have comm (X Y : I → Tokens) : crowd X Y = crowd Y X := funext fun _ => Finset.union_comm _ _
  have e := rootsDrop adj (A := B) (B := A) (m := m) (w := w)
    (by rw [comm]; exact h.mark) (by rw [comm]; exact h.spare)
    (h.alloc.mono fun _ z => z.disjoint.symm) auth
  rw [comm B, comm (roots r)] at e
  refine ⟨⟨e.1,e.2.1,h.high,?_⟩,e.2.2⟩
  exact (h.alloc.and auth).mono fun _ ⟨x,y⟩ => x.mono le_rfl y.principal.subset

theorem Intent.nonneg (h : Intent s w slots A B m) :
    ∀ᶠ i in s.U.f, 0 ≤ (crowd A B i).width :=
  h.mark.width.le.mono fun _ k => h.mark.white.nonneg.trans k

theorem Intent.passive_nonneg (h : Intent s w slots A B m) :
    ∀ᶠ i in s.U.f, 0 ≤ (B i).width := by
  filter_upwards [h.alloc, h.nonneg] with i e k c
  have a : (crowd A B i).onSlots slots = A i := by
    ext t
    simp only [Tokens.onSlots, crowd, Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨x,y⟩ => x.resolve_right fun b => e.passive _ b y, fun x => ⟨.inl x,e.active _ x⟩⟩
  have t := (crowd A B i).width_onSlots slots c
  rw [a] at t
  have z : (crowd A B i).width c = (A i).width c + (B i).width c :=
    congrFun (Tokens.width_union e.disjoint) c
  rw [t] at z
  split at z
  · have hb := add_left_cancel (z.symm.trans (add_zero _).symm)
    exact hb.ge
  · rw [zero_add] at z
    rw [←z]
    exact k c

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
