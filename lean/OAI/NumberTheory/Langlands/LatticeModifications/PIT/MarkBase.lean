module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Anchor
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Roll
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.EdgePay

/-!
# Marked tests and principal reduction

A mark is testable for vacancy. Any principal root is an ordinary
mark, accepting the leftover tokens. Thus a receipt for the mark
parameterizes it, up to negligible errors, by the root word.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I : Type} {s : Station I} {x : Qty} {A B Y : I → Tokens} {m : I → Marker}

theorem Near.bounded {w : I → Qty} (h : Near s w x) :
    ∃ R, ∀ᶠ i in s.U.f, ∀ c, w i c ≤ R := by
  let f := fun c => x c + s.pad + 1
  obtain ⟨R,d⟩ := (s.F.finite_toSet.image f).bddAbove
  refine ⟨max 0 R,?_⟩
  have e : ∀ᶠ i in s.U.f, ∀ c ∈ s.F, w i c ≤ f c :=
    (eventually_all_finset _).mpr fun c _ => h.upper c 1 zero_lt_one
  filter_upwards [h.current,e] with i k u c
  by_cases p : c ∈ s.F
  · exact le_max_of_le_right ((u c p).trans (d ⟨c,p,rfl⟩))
  rw [k c p]
  exact le_max_left ..

theorem has_margin {F : Face} (h : F.White x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Tokens, x ≤ A.width → Margin F δ A := by
  let S := F.filter (fun c => 0 < x c)
  obtain ⟨d,p,q⟩ : ∃ d : ℚ, 0 < d ∧ ∀ c ∈ S, d ≤ x c := by
    by_cases hs : S.Nonempty
    · obtain ⟨c,e,k⟩ := Finset.exists_min_image S x hs
      exact ⟨_,(Finset.mem_filter.mp e).2,k⟩
    exact ⟨1,zero_lt_one,fun c p => (hs ⟨c,p⟩).elim⟩
  refine ⟨d,by exact_mod_cast p,?_⟩
  intro A g s hs
  obtain ⟨k,e⟩ := h.positive s hs
  have i : (s,k) ∈ F := by
    by_contra n
    exact e.ne' (h.supports (s,k) n)
  exact ⟨k,i,Rat.cast_le.mpr ((q _ (Finset.mem_filter.mpr ⟨i,e⟩)).trans (g _))⟩

theorem Mark.test (h : Mark s x A m) :
    ∃ R δ : ℝ, 0 < δ ∧ ∀ᶠ i in s.U.f,
      TestWord s.F (s.K i) R (A i) (m i) ∧ Margin s.F δ (A i) := by
  obtain ⟨R,e⟩ := h.width.bounded
  obtain ⟨δ,p,d⟩ := has_margin h.white
  refine ⟨R,δ,p,?_⟩
  filter_upwards [h.width.le,h.width.current,e,h.allowed.valid,h.allowed.fits,h.marked]
    with i k s e v f ⟨m,n⟩
  exact ⟨⟨⟨v,f,s,h.white.nonneg.trans k,fun c => Rat.cast_le.mpr (e c)⟩,m,n⟩,d _ k⟩

theorem principal_marker {A X : Tokens} {m : Marker}
    (h : Principal A X) (s : m.word ⊆ A) : m.word ⊆ X := by
  intro t p
  have a := s p
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp p
  exact h.marks _ a _ _ rfl

theorem principal_marked {A X : Tokens} {m : Marker} {K : Kit}
    (h : Principal A X) (k : K.Marked A m) : K.Marked X m where
  subset := principal_marker h k.subset
  before := by
    intro a p
    obtain ⟨s,t⟩ := Finset.mem_sdiff.mp p
    exact k.before _ (Finset.mem_sdiff.mpr ⟨h.subset s,t⟩)

theorem Mark.principal (h : Mark s x A m) (sa : s.Adjusted) (sp : RoleSpare s.U A)
    (e : ∀ᶠ i in s.U.f, Principal (A i) (B i)) :
    OrdMark s x B m ∧ RoleSpare s.U B := by
  have u := e.mono fun _ p => p.subset
  have v := sp.mono u
  exact ⟨⟨⟨h.white,h.width.congr_width (e.mono fun _ p => p.width.symm),
    h.allowed.mono u, (e.and h.marked).mono (fun _ ⟨p,k,t⟩ => ⟨principal_marked p k,t⟩),
    h.gate,sa.trim _ v⟩,e.mono fun _ p => p.plain⟩,v⟩

variable {M : Machine I} {p : Lamps M} {r : ∀ i, Slip M i}

theorem Auth.root (e : Auth s A r) (sa : s.Adjusted) (h : Mark s x A m)
    (sp : RoleSpare s.U A) :
    OrdMark s x (fun i => (r i).root) m ∧ RoleSpare s.U (fun i => (r i).root) :=
  h.principal sa sp (e.mono fun _ p => p.principal)

theorem Auth.credit (e : Auth s A r) (a : Allowed s.U s.K s.F A)
    (sp : RoleSpare s.U A) :
    Credit s (fun i => (r i).fee) := by
  have u : ∀ᶠ i in s.U.f, (r i).rest ⊆ A i := by
    filter_upwards [e] with i p
    rw [p.rest]
    exact Finset.sdiff_subset
  refine ⟨a.mono u,sp.mono u,?_,e.mono fun _ p => p.mint⟩
  filter_upwards [e] with i p
  rw [p.rest, Tokens.width_sdiff p.principal.subset, p.principal.width, sub_self]

theorem Auth.fits (e : Auth s A r) (h : Mark s x A m) :
    Fits s (fun i => (r i).root) m (fun i => (r i).rest) where
  disj := by
    filter_upwards [e] with i p
    rw [p.rest]
    exact Finset.disjoint_sdiff
  before := by
    filter_upwards [e,h.marked] with i p ⟨k,_⟩
    rw [p.rest]
    intro a g
    obtain ⟨u,v⟩ := Finset.mem_sdiff.mp g
    exact k.before a (Finset.mem_sdiff.mpr
      ⟨u, fun w => v (principal_marker p.principal k.subset w)⟩)

theorem Auth.join (e : Auth s A r) :
    ∀ᶠ i in s.U.f, (r i).root ∪ (r i).rest = A i := by
  filter_upwards [e] with i p
  rw [p.rest, Finset.union_sdiff_of_subset p.principal.subset]

theorem Vacant.kick_mark {g : Coins M Y} (v : Vacant s p g)
    (h : Mark s x A m) (hf : Fits s A m Y) :
    Small s p m (fun i => (kick p (g i) (A i)).ker.obj) ∧
    Small s p m (fun i => (kick p (g i) (A i)).range.quot) := by
  obtain ⟨_,_,d,t⟩ := h.test
  exact v _ _ _ _ d t hf

theorem Vacant.mark {g : Coins M Y} (v : Vacant s p g)
    (h : Mark s x A m) (hf : Fits s A m Y)
    (e : ∀ᶠ i in s.U.f, A i ∪ Y i = B i) :
    let f := fun i => (p i).eye.map (put M i (A i) (Y i) (B i) (g i))
    Small s p m (fun i => (f i).ker.obj) ∧ Small s p m (fun i => (f i).range.quot) := by
  obtain ⟨a,b⟩ := v.kick_mark h hf
  dsimp only
  constructor
  · refine Tendsto.congr' ?_ a
    filter_upwards [e] with i q
    rw [← q]
    rfl
  · refine Tendsto.congr' ?_ b
    filter_upwards [e] with i q
    rw [← q]
    rfl

theorem Mark.fee (h : Mark s x A m) {B} (a : Anchor s p B)
    (sp : RoleSpare s.U A) (e : Auth s A r) :
    let f := fun i => (p i).eye.map ((r i).map (A i))
    Small s p m (fun i => (f i).ker.obj) ∧ Small s p m (fun i => (f i).range.quot) :=
  (a.clears _ (e.credit h.allowed sp)).mark
    (e.root a.toAdjusted h sp).1.toMark (e.fits h) e.join

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
