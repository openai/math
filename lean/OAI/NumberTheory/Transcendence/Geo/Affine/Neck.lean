module

public import OAI.NumberTheory.Transcendence.Geo.Betti.SubExcise
public import OAI.NumberTheory.Transcendence.Geo.Betti.SubTriple

/-! # Suspension kernel control

In a suspension Y over X, with boundary s = D ∪ b, we must
control the effect of forgetting the boundary over D. We use the
fact that on D the open inclusion extends across the puncture.

Let T be the open (a product with Gm in the application). We show:
a relative class which becomes zero after forgetting restricts to T
as a class coming from X. Here the only excision hypothesis is that
D excises (s,b), and similarly over T. Thus one could use different
models in place of D and its pullback over T.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

open Set Topology

variable {X Y Z D E : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace D] [TopologicalSpace E] (R : Type) [Ring R] {i j : ℤ}
  {s : Set X} {t : Set Y} {u : Set Z}

lemma subPull_square {d : Set D}
    {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, D)} {k : C(D, Z)}
    (hf : MapsTo f s t) (hg : MapsTo g t u)
    (hh : MapsTo h s d) (hk : MapsTo k d u)
    (w : ∀ x, g (f x) = k (h x)) (z : subH R u i) :
    subPull R f hf i (subPull R g hg i z) =
    subPull R h hh i (subPull R k hk i z) := by
  have e : g.comp f = k.comp h := ContinuousMap.ext w
  simp only [subPull_comp_apply, e]

/-- Lift of a map landing in the boundary. -/
def inNeck (d : C(D, X)) (hd : ∀ a, d a ∈ s) : C(D, s) :=
  ⟨fun a => ⟨d a, hd a⟩, d.continuous.subtype_mk _⟩

lemma mapsTo_neck (b : Set X) (d : C(D, X)) (hd : ∀ a, d a ∈ s) :
    MapsTo (inNeck d hd) (d ⁻¹' b) (subVal s ⁻¹' b) :=
  fun _ h => h

/-- Excision on the neck (s,b). -/
def NeckExcision (s b : Set X) (d : C(D, X)) : Prop :=
  ∃ hd : ∀ a, d a ∈ s,
    ∀ i, Function.Bijective (subPull R (inNeck d hd) (mapsTo_neck b d hd) i)

variable {T W A : Type} [TopologicalSpace T] [TopologicalSpace W]
  [TopologicalSpace A] {b : Set X}

set_option backward.isDefEq.respectTransparency.types false in
lemma suspension_kernel (hb : b ⊆ s)
    (p : C(T, X)) (q : C(Y, X))
    (k : C(T, Y)) (hk : ∀ x, q (k x) = p x)
    (d : C(D, X)) (dt : C(W, T))
    (hd : NeckExcision R s b d)
    (ht : NeckExcision R (p ⁻¹' s) (p ⁻¹' b) dt)
    -- extension across a trivial bundle with contractible fiber
    (u : C(W, E)) (v : C(E, Y)) (r : C(E, D))
    (hu : ∀ a, k (dt a) = v (u a))
    (hv : ∀ a, q (v a) = d (r a))
    [ContractibleSpace A] (e : E ≃ₜ D × A) (he : ∀ a, (e a).1 = r a)
    (x : subH R (q ⁻¹' s) j)
    (hx : subForget R (preimage_mono hb) j x = 0) :
    ∃ y, subPull R k (mapsTo_over p q k hk s) j x =
      subPull R p (mapsTo_preimage p s) j y := by
  let i := j - 1
  have h : i+1=j := sub_add_cancel j 1
  obtain ⟨ds, dx⟩ := hd
  obtain ⟨ts, tx⟩ := ht
  -- geometric identities and landing
  have sq (a : W) : p (dt a) = d (r (u a)) := by rw [← hk, hu, hv]
  have vs (a : E) : v a ∈ q ⁻¹' s := by
    rw [mem_preimage, hv]
    exact ds _
  have mv : MapsTo (inNeck v vs) (r ⁻¹' (d ⁻¹' b))
      (subVal (q ⁻¹' s) ⁻¹' (q ⁻¹' b)) := by
    intro a ha
    change q (v a) ∈ b
    rw [hv]
    exact ha
  have mu : MapsTo u (dt ⁻¹' (p ⁻¹' b)) (r ⁻¹' (d ⁻¹' b)) := by
    intro a ha
    change d (r (u a)) ∈ b
    rw [← sq]
    exact ha
  -- express x as a boundary, then the restriction over D as pulled back from D
  obtain ⟨z,rfl⟩ := (exact_subBoundary_subForget R _ h x).mp hx
  obtain ⟨a,ha⟩ := (subPull_bijective_triv R r e he (d ⁻¹' b) i).surjective
    (subPull R _ mv i z)
  obtain ⟨c,rfl⟩ := (dx i).surjective a
  refine ⟨subBoundary R s b h c, ?_⟩
  rw [subPull_subBoundary R h k _ (mapsTo_over p q k hk b),
    subPull_subBoundary R h p _ (mapsTo_preimage p b)]
  -- compare after restriction to W
  apply congrArg
  apply (tx i).injective
  rw [subPull_square R _ _ mu mv (fun t => Subtype.ext (hu t)) z, ← ha]
  rw [subPull_comp_apply R u mu r]
  exact (subPull_square R _ _ _ _ (fun t => Subtype.ext (sq t)) c).symm

end OAI.NumberTheory.Transcendence.Betti
