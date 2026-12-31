module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Assemble
public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicLevels
public import OAI.NumberTheory.Langlands.FlagPoint.Split
public import OAI.NumberTheory.Langlands.IsBCBasis

/-! # Split flag mosaic paths -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open FlagShape Module Submodule

variable {R B V : Type} [CommRing R] [CommRing B] [AddCommGroup V] [Module R V]
variable {z : R} {π : R →+* B} {J : Type}

namespace Inverts

/-- Span after diagonal scaling. -/
def diagSpan (h : Inverts z V) (g : J → V) (d : J → ℤ) : Submodule R V :=
  span R (Set.range (fun j => h.vec (d j) (g j)))

variable (h : Inverts z V)

lemma shift_diagSpan (g : J → V) (d : J → ℤ) (i : ℤ) :
    h.shift i (h.diagSpan g d) = h.diagSpan g (fun j => i + d j) := by
  rw [shift, diagSpan, diagSpan, map_span, ← Set.range_comp]
  simp only [vec_add]
  rfl

variable {L : Submodule R V} (β : Basis J R L)

lemma shift_basis (i : ℤ) :
    h.shift i L = h.diagSpan (fun j => β j) (fun _ => i) := by
  have e : L = span R (Set.range (L.subtype ∘ β)) := by
    rw [Set.range_comp, ← map_span, β.span_eq, map_subtype_top]
  unfold shift
  nth_rw 1 [e]
  rw [map_span, ← Set.range_comp]
  rfl

variable (H : Leg z π) [Fintype J] {m : ℕ} {r : Fin m → ℕ} (l : Level r J)

include H in
lemma mem_path_split (x : L) (v : Fin (m+1)) :
    (x : V) ∈ flagPath (FlagPoint.split ((isBC_toChange π L).basis β) l) v ↔
      ∀ j, (l.level j).val < v.val → z ∣ β.repr x j := by
  rw [(tracks_flagPath ..).mem, FlagPoint.split_mem, IsBC.basis_repr]
  exact forall_congr' fun j => imp_congr_right fun _ => H.kernel _

include H in
lemma path_split (v : Fin (m+1)) :
    flagPath (FlagPoint.split ((isBC_toChange π L).basis β) l) v =
      h.diagSpan (fun j => β j) (fun j => if (l.level j).val < v.val then 1 else 0) := by
  let f := FlagPoint.split ((isBC_toChange π L).basis β) l
  let y (j : J) := h.vec (if (l.level j).val < v.val then 1 else 0) (β j)
  let D := span R (Set.range y)
  change flagPath f v = D
  apply le_antisymm
  · suffices ∀ x : L, (x : V) ∈ flagPath f v → L.subtype x ∈ D from
      fun x hx => this ⟨x, (tracks_flagPath f v).le hx⟩ hx
    intro x hx
    rw [← β.sum_repr x, map_sum]
    refine sum_mem (fun j _ => ?_)
    rw [map_smul]
    have hy : y j ∈ D := subset_span (Set.mem_range_self j)
    unfold y at hy
    split at hy
    · rename_i hj
      rw [vec_one] at hy
      obtain ⟨a,ha⟩ := (mem_path_split β H l x v).mp hx j hj
      rw [ha, mul_comm, mul_smul]
      exact D.smul_mem _ hy
    · rw [vec_zero] at hy
      exact D.smul_mem _ hy
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    change y j ∈ flagPath f v
    unfold y
    split
    · rw [vec_one]
      exact (isModification_modify (f.project v) H).smul_mem (β j).property
    · rename_i hj
      rw [vec_zero]
      apply ((tracks_flagPath f v).mem _).mpr
      rw [← (isBC_toChange π L).basis_apply β]
      exact FlagPoint.split_basis_mem _ _ (not_lt.mp hj)

end Inverts

namespace Mosaic

variable {n : ℕ} {E : Type} {w : List (Step n E)} (a : Mosaic w)
variable {L : E → Submodule R V} (β : ∀ e, Basis (Fin n) R (L e)) (l : a.Levels)

variable (π) in
/-- Split flags. -/
def split : a.Flags π L :=
  fun b => FlagPoint.split ((isBC_toChange π _).basis (β _)) (l b)

lemma split_injective [Nontrivial B] :
    Function.Injective (a.split (π := π) β) := by
  intro l l' e
  exact funext (fun b => FlagPoint.split_injective _ (congrFun e b))

variable (H : Leg z π) (h : Inverts z V)

include H

/-- Vertex formula also for a single block split in some basis. -/
lemma Assembled.split_block {X} {F : a.Flags π L} (hx : Assembled h F X)
    (b : a.Block) (β' : Basis J R (L b.val.factor)) [Fintype J]
    (l' : Level b.val.wt J)
    (he : F b = FlagPoint.split ((isBC_toChange π _).basis β') l')
    (v : b.val.Vertex) :
    X (b.val.vertex v) b.val.factor = h.diagSpan (fun j => β' j)
      (fun j => b.val.power v + if (l'.level j).val < v.val then 1 else 0) := by
  rw [hx.vertex b v, he, h.path_split _ H, h.shift_diagSpan]

lemma assemble_split {d} (hd : (a.idxs l).Exponents d) (v : Fin (w.length+1)) (e : E) :
    assemble H h (a.split (π := π) β l) v e =
      h.diagSpan (fun j => β e j) (d v e) := by
  have hx := assembled H h (a.split (π := π) β l)
  refine a.vertex_cases (P := fun e v => assemble H h (a.split (π := π) β l) v e =
    h.diagSpan (fun j => β e j) (d v e)) ?_ ?_ e v
  · intro e v hv
    rw [hx.boundary _ _ hv, funext (a.boundary_exp l hd e v hv)]
    exact h.shift_basis (β e) _
  · intro b hb v
    let c : a.Block := ⟨b,hb⟩
    refine (hx.split_block a H h c (β _) (l c) rfl v).trans ?_
    congr 1
    exact funext fun j => by
      have he := a.vertex_exp l hd c v j
      rw [a.boundary_exp l hd _ _ (a.boundary_start c.property)] at he
      exact he.symm

end Mosaic
end OAI.NumberTheory.Langlands.LatticeModifications
