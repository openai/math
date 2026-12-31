module

public import OAI.NumberTheory.Langlands.WireSys.Fan
public import OAI.NumberTheory.Langlands.WireSys.OpBasic
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecLocus

/-!
# Taking opposites and postcomposing

Tools to move from passive to active fan criteria.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys
open Filter Topology

universe u
variable {C : Ac.{u}} [Tensor C]
  {I J K : Type} {U : UFrame I} {V : UFrame J} {W : UFrame K}
  {X : I → WireSys C} {Y : J → WireSys C} {Z : K → WireSys C}

section
variable {S : WireSys C} {p : ∀ i, S.Spec (X i)} {X' : I → WireSys C}

theorem Crystal.of_post {r : ∀ i, (X i).Spec (X' i)}
    (h : Crystal U (fun i => (r i).comp (p i))) :
    Crystal U p :=
  fun x y => tendsto_of_tendsto_of_tendsto_of_le_of_le (h x y) tendsto_const_nhds
    (fun i => (r i).dist_sp_le _ _) (fun i => (p i).dist_sp_le x y)

theorem Crystal.post (r : ∀ i, (X i).Emb (X' i)) (h : Crystal U p) :
    Crystal U (fun i => (r i).spec.comp (p i)) :=
  fun x y => (h x y).congr (fun i => ((r i).dist_app _ _).symm)

theorem facet_post {A} (r : ∀ i, (X i).Spec (X' i)) {x : S.pred A} {y}
    (h : (facet U p).rel x y) :
    (facet U (fun i => (r i).comp (p i))).rel x (fun i => (r i).sp (y i)) :=
  squeeze_zero (fun _ => dist_nonneg) (fun i => (r i).dist_sp_le _ _) h

theorem facet_op_iff {A} {x : S.pred A} {y : ∀ i, (X i).pred A} :
    (facet U (fun i => (p i).op)).rel (S.toOp A x) (fun i => (X i).toOp A (y i)) ↔
    (facet U p).rel x y := by
  change Tendsto _ _ _ ↔ Tendsto _ _ _
  simp only [Spec.op_sp, dist_toOp]

theorem Crystal.op_iff :
    Crystal U (fun i => (p i).op) ↔ Crystal U p := by
  constructor
  · intro h A x y
    simpa only [Spec.op_sp, dist_toOp] using h (S.toOp A x) (S.toOp A y)
  · intro h A x y
    obtain ⟨x, rfl⟩ := (S.toOp A.unop).surjective x
    obtain ⟨y, rfl⟩ := (S.toOp A.unop).surjective y
    change Tendsto (fun i =>
      dist ((X i).toOp _ ((p i).sp x)) ((X i).toOp _ ((p i).sp y))) U.f
      (𝓝 (dist (S.toOp _ x) (S.toOp _ y)))
    simp only [dist_toOp]
    exact h x y

end

namespace Fuze

variable {b : U.Branch V} {c : V.Branch W}
  {f : Fuze X Y} {g : Fuze Y Z} {h : Fuze X Z}
  {Y' : J → WireSys C} {Z' : K → WireSys C}

abbrev op (f : Fuze X Y) : Fuze (fun i => (X i).op) (fun j => (Y j).op) :=
  fun i j => (f i j).op

theorem Real.op_iff : f.op.Real b ↔ f.Real b :=
  eventually_congr (.of_forall fun _ => Crystal.op_iff)

theorem Triangle.op (H : Triangle b c f g h) :
    Triangle b c f.op g.op h.op :=
  H.mono fun _ hi A x => facet_op_iff.mpr (hi A.unop x)

abbrev post (f : Fuze X Y) (r : ∀ j, (Y j).Spec (Y' j)) : Fuze X Y' :=
  fun i j => (r j).comp (f i j)

theorem Real.of_post {r : ∀ j, (Y j).Spec (Y' j)}
    (H : (f.post r).Real b) : f.Real b :=
  H.mono fun _ hi => Crystal.of_post hi

theorem Real.post (H : f.Real b) (r : ∀ j, (Y j).Emb (Y' j)) :
    (f.post (fun j => (r j).spec)).Real b :=
  H.mono fun _ hi => Crystal.post r hi

theorem Triangle.post (H : Triangle b c f g h) (r : ∀ k, (Z k).Spec (Z' k)) :
    Triangle b c f (g.post r) (h.post r) :=
  H.mono fun _ hi A x => facet_post r (hi A x)

variable {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'}
  {d : I' → I} {e : J' → J} {a : U'.Branch V'}
  {p : Fuze (X ∘ d) (Y ∘ e)}

theorem Twin.op (H : Twin b a d e f p) : Twin b a d e f.op p.op :=
  ⟨H.bridges, H.near.mono fun _ hi A x => facet_op_iff.mpr (hi A.unop x)⟩

theorem Twin.post (H : Twin b a d e f p) (r : ∀ j, (Y j).Spec (Y' j)) :
    Twin b a d e (f.post r) (p.post fun j => r (e j)) :=
  ⟨H.bridges, H.near.mono fun _ hi A x => facet_post (fun j => r (e j)) (hi A x)⟩

end Fuze
end OAI.NumberTheory.Langlands.WireSys
