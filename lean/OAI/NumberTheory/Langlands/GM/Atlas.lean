module

public import OAI.NumberTheory.Langlands.GM.Coordinates

/-!
# Tensor identifications for a particular choice of frames
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open LocalWD Module
open scoped TensorProduct

variable {k Γ W S : Type} [Field k] [CharZero k] [Group Γ] [Group W]
  [TopologicalSpace W] [WeilDegree W] [CommRing S] [Algebra k S]
  {C : Comparison k Γ W S}
  {n : Type} [Fintype n] [DecidableEq n]
  {G : Subgroup (Gl n k)} {p : Γ →* G}

variable (C p) in
/-- A choice of frames on algebraic modules. -/
structure Atlas where
  D {X : FRep k G} (hx : X.Algebraic) : WD k W
  F {X : FRep k G} (hx : X.Algebraic) : C.Frame (X.comp p) (D hx)

namespace Atlas

variable (A : Atlas C p)

abbrev Idents := ∀ (X : FRep k G) (hx : X.Algebraic), A.D hx ≃ₗ[k] X

/-- A normalized tensor identification (at these particular frames). -/
structure Normalized (i : A.Idents) : Prop where
  natural {X Y : FRep k G} (hx : X.Algebraic) (hy : Y.Algebraic)
    (f : X.Hom Y) (x : A.D hx) :
    i Y hy ((A.F hx).map (A.F hy) (f.restrict p) x) = f (i X hx x)
  tensor {X Y : FRep k G} (hx : X.Algebraic) (hy : Y.Algebraic)
    (x : A.D hx) (y : A.D hy) :
    i _ (hx.tensor hy)
      (((A.F hx).tensor (A.F hy)).map (A.F (hx.tensor hy)) (.id _) (x ⊗ₜ[k] y)) =
        i _ hx x ⊗ₜ[k] i _ hy y
  constant {X : FRep k G} (hx : X.Algebraic) (hd : Discrete X) :
    (A.F hx).Constant (i X hx)

abbrev atFrames (c : Coordinates C p) : A.Idents :=
  fun _ hx => c.iso hx (A.F hx)

theorem normalized (c : Coordinates C p) : A.Normalized (A.atFrames c) where
  natural hx hy f x := c.natural hx hy _ _ f x
  constant hx hd := c.constant hx hd _
  tensor hx hy x y := by
    have h := c.natural (hx.tensor hy) (hx.tensor hy)
      ((A.F hx).tensor (A.F hy)) (A.F (hx.tensor hy)) (.id _) (x ⊗ₜ[k] y)
    rw [c.tensor] at h
    exact h

variable [IsAlgClosed k]

private theorem related (e : Works C p)
    {i j : A.Idents} (h : A.Normalized i) (h' : A.Normalized j) :
    ∃ g : G, g.val ∈ idComp k G ∧ ∀ (X : FRep k G) hx x, X.ρ g (i X hx x) = j X hx x := by
  let t (X : FRep k G) hx := ((i X hx).symm.trans (j X hx)).toLinearMap
  have ht (X : FRep k G) hx x : t X hx (i X hx x) = j X hx x :=
    congrArg _ ((i X hx).symm_apply_apply x)
  have hd (X : FRep k G) hx (d : Discrete X) : t X hx = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨x,rfl⟩ := (i X hx).surjective x
    rw [ht,(h.constant hx d).unique (h'.constant hx d)]
    rfl
  have hop : IsTensorOp t := by
    constructor
    · intro X Y hx hy f x
      obtain ⟨x,rfl⟩ := (i X hx).surjective x
      rw [← h.natural hx hy,ht,ht,h'.natural]
    · intro X Y hx hy x y
      obtain ⟨x,rfl⟩ := (i X hx).surjective x
      obtain ⟨y,rfl⟩ := (i Y hy).surjective y
      rw [← h.tensor,ht,ht,ht,h'.tensor]
    · exact hd _ _ (fun _ _ => rfl)
  obtain ⟨g,hg⟩ := hop.exists_group e.closed
  refine ⟨g,?_,fun X hx x => by rw [hg _ hx,ht]⟩
  obtain ⟨X,hx,hk⟩ := detector e.closed
  change g ∈ (idComp k G).subgroupOf G
  rw [← hk,MonoidHom.mem_ker,hg _ hx]
  exact hd X hx hk.ge

/-- For *any* particular frames, normalized tensor identification iff
induced by system on all frames. -/
theorem iff_coordinates (e : Works C p) (i : A.Idents) :
    A.Normalized i ↔ ∃ c, A.atFrames c = i := by
  constructor
  · intro h
    obtain ⟨c⟩ := e.coordinates
    obtain ⟨g,hg,hi⟩ := A.related e (A.normalized c) h
    refine ⟨c.act g hg,funext fun X => funext fun hx => LinearEquiv.ext fun x => ?_⟩
    exact hi X hx x
  · rintro ⟨c,rfl⟩
    exact A.normalized c

end Atlas
end OAI.NumberTheory.Langlands.GM
