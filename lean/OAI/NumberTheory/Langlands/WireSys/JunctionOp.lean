module

public import OAI.NumberTheory.Langlands.WireSys.OpBasic
public import OAI.NumberTheory.Langlands.WireSys.Crystal
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecLocus

/-!
Taking the opposite orientation of junctions and crystals.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

open Filter
open scoped Topology

variable {C : Ac} [Tensor C] {I : Type*}
  {S : WireSys C} {T : I → WireSys C}

namespace Junction

/-- Reading the same junction in the opposite orientation. -/
def op (k : S.Junction T) : S.op.Junction (fun i => (T i).op) :=
  ⟨fun {X} => @k.rel X.unop⟩

variable {k : S.Junction T} {U : UFrame I}

theorem op_rel {X : C} {p : S.pred X} {x} :
    k.op.rel (S.toOp _ p) (fun i => (T i).toOp _ (x i)) ↔ k.rel p x :=
  .rfl

theorem Valid.op (h : k.Valid U) : k.op.Valid U where
  lifts _ := h.lifts _
  top := h.bot
  bot := h.top
  sup := h.inf
  inf := h.sup
  map f := h.pre f.unop
  pre f := h.map f.unop
  cyl Y := h.cyl Y.unop
  rank {X _ _} p := (h.tendsto_mass X.unop).sub (h.rank p)
  close hx hd := h.close hx (hd.congr fun _ => (T _).dist_toOp _ _)

end Junction

section
variable {I : Type} (U : UFrame I) {P : I → WireSys C}
  (f : ∀ i, S.Spec (P i)) {X : C}

/-- Facets commute with reversal. -/
theorem facet_op : facet U (fun i => (f i).op) = (facet U f).op := by
  apply Junction.ext
  intro Y p x
  have e : (fun i => dist ((f i).op.sp p) (x i)) =
      fun i => dist ((f i).sp (X := Y.unop) p) (x i) :=
    funext fun i => (P i).dist_toOp _ _
  change Tendsto _ _ _ ↔ _
  rw [e]
  rfl

variable {U f} in
theorem Crystal.op (h : Crystal U f) : Crystal U (fun i => (f i).op) := by
  intro Y p q
  rw [show dist p q = dist ((S.toOp Y.unop).symm p) ((S.toOp _).symm q)
    from S.dist_toOp _ _]
  exact (h _ _).congr (fun i => ((P i).dist_toOp ..).symm)

end

namespace Junction

variable {k : S.Junction T} {U : UFrame I} {X : C} {J : Type*} (h : k.Valid U)

include h in
theorem Valid.finset_inf (s : Finset J) (p : J → S.pred X)
    (q : ∀ i, J → (T i).pred X)
    (hp : ∀ j ∈ s, k.rel (p j) (fun i => q i j)) :
    k.rel (s.inf p) (fun i => s.inf (q i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.inf_empty] using h.top
  | @insert j s _ ih =>
    simp only [Finset.inf_insert]
    exact h.inf (hp j (Finset.mem_insert_self ..))
      (ih (fun _ hm => hp _ (Finset.mem_insert_of_mem hm)))

end Junction

section
variable {I : Type} {U : UFrame I} {P Q : I → WireSys C}
  {f g : ∀ i, S.Spec (P i)} {q : ∀ i, (P i).Spec (Q i)}

theorem Crystal.of_comp (h : Crystal U (fun i => (q i).comp (f i))) :
    Crystal U f := fun x y =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le (h x y) tendsto_const_nhds
    (fun i => (q i).dist_sp_le ..) (fun i => (f i).dist_sp_le ..)

theorem Crystal.of_op (h : Crystal U (fun i => (f i).op)) : Crystal U f := by
  intro X p z
  rw [← S.dist_toOp p z]
  exact (h _ _).congr (fun i => (P i).dist_toOp ..)

/-- Pointwise vanishing error doesn't change a facet. -/
theorem facet_congr (e : ∀ X (x : S.pred X), Tendsto
    (fun i => dist ((f i).sp x) ((g i).sp x)) U.f (𝓝 0)) :
    facet U f = facet U g := by
  apply Junction.ext
  intro X x y
  exact ⟨facet_trans ((e _ x).congr (fun _ => dist_comm ..)), facet_trans (e _ x)⟩

end
end OAI.NumberTheory.Langlands.WireSys
