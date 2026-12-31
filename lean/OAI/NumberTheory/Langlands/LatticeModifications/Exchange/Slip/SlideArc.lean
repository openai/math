module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slit
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.MapFramed

/-!
# Arcs of marked chains

Throughout here the tags are fixed elements, not varying on the arc.
The field may be `Cp`-tilt or any complete algebraically closed extension.
We work on strict affinoid charts, with the finite-cover notion of locality.

An arc is a classical-point function which is locally given by frames.
The rational frame uses the same bracket completion as at classical points
but now over the powerbounded perfected analytic functions (Ban). The overlap
condition is fully captured by pointwise equality; see `SlideOverlap`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip

open AlgebraicGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K]
  {A B D : Slip K}
  {p : ℕ} [Fact p.Prime] [CharP K p]
  {n : ℕ} {E : Type}
  {P : Profile n E} (π : Equiv.Perm E) (c : P.Panel → Tag p K)

abbrev tags (A : Slip K) :=
  Tags.ofTag P π (fun i => A.tag (c i))

omit [Fact p.Prime] [CharP K p] in
lemma mapBd (f : A →ₐ[K] B) : DepthBound p (map f) 1 :=
  .of_le fun x => Ban.norm_map_le f x

omit [Fact p.Prime] [CharP K p] in
lemma evalBd (x : A.pt) : DepthBound p (eval x) 1 :=
  .of_le fun _ => Ban.norm_eval_le ..

def along (f : A →ₐ[K] B) : Tags.Hom (A.tags π c) (B.tags π c) :=
  Tags.wittHom π (mapBd f) (fun i =>
    have e : (map f).comp A.includeBall = B.includeBall :=
      RingHom.ext (fun _ => map_include ..)
    congrArg (fun g => WittVector.map g (c i).α) e)

def sample (x : A.pt) : Tags.Hom (A.tags π c) (Tags.ofTag P π c) :=
  Tags.wittHom π (evalBd x) (fun i =>
    have e : (eval x).comp A.includeBall = .id _ :=
      RingHom.ext (fun _ => eval_include ..)
    congrArg (fun g => WittVector.map g (c i).α) e)

lemma sample_along (f : A →ₐ[K] B) (x : B.pt) :
    sample π c (x.comp f) = (sample π c x).comp (along π c f) := by
  have e : eval (x.comp f) = (eval x).comp (map f) :=
    RingHom.ext fun _ => (eval_map ..).symm
  apply Tags.Hom.ext (congrArg (WittVector.map (p:=p)) e)
  have w : ∀ (f g : A.ball →+* unitBall K) (d : ℝ)
      (h : DepthBound p f 1) (j : DepthBound p g d), f = g → Frame.map f h = Frame.map g j := by
    rintro _ _ _ _ _ rfl; exact Frame.map_eq ..
  exact (w _ _ _ (evalBd _) ((evalBd x).comp (mapBd f)) e).trans
    (Frame.map_comp (evalBd x) (mapBd f))

/-- Locally framed family (on a strict affinoid test). -/
def IsArc (A : Slip K) (w : A.pt → (Tags.ofTag P π c).String) :=
  A.Locally fun B f => ∃ v : (B.tags π c).Framed,
    ∀ x : B.pt, v.string.map (sample π c x) = w (x.comp f)

lemma isArc (v : (A.tags π c).Framed) :
    A.IsArc π c (fun x => v.string.map (sample π c x)) :=
  .self ⟨v,fun _ => rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip
