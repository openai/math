module

public import OAI.Analysis.Fredholm.Index
public import OAI.Yamabe.Fredholm.Orientation

namespace OAI

public section

open Module

namespace Yamabe.Fredholm

noncomputable section

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private opaque signTorsor (_L : E →L[ℝ] F) :
    Σ T : Type, Torsor ℤˣ T := ⟨ℤˣ, inferInstance⟩

/-- Sign torsor of determinant orientations of the real Fredholm operator `L`. -/
def DetOrientation (L : E →L[ℝ] F) : Type := (signTorsor L).1

@[no_expose]
instance (L : E →L[ℝ] F) : Torsor ℤˣ (DetOrientation L) :=
  (signTorsor L).2

namespace DetOrientation

/-- A kernel orientation and a cokernel orientation specify a determinant orientation.
Changing either orientation changes the sign. -/
def pair (L : E →L[ℝ] F) :
    LinearOrientation L.ker →ₛ LinearOrientation (F ⧸ L.range) →ₛ DetOrientation L :=
  SignEquiv.pair (LinearOrientation.pos _) (SignEquiv.pair (LinearOrientation.pos _) (Classical.arbitrary (DetOrientation L)))

@[expose] section

/-- Positive determinant orientation of an invertible operator. -/
@[irreducible]
def plus (L : E →L[ℝ] F) : DetOrientation L :=
  pair L (LinearOrientation.pos _) (LinearOrientation.pos _)

/-- For surjective operators, identify determinant orientation with kernel orientation. -/
@[irreducible]
def kernelOrientation (L : E →L[ℝ] F) : DetOrientation L →ₛ LinearOrientation L.ker :=
  SignEquiv.pair (plus L) (LinearOrientation.pos _)

/-- Transport by equality of operators. -/
def cast {L L' : E →L[ℝ] F} (h : L = L') : DetOrientation L →ₛ DetOrientation L' :=
  h ▸ SignEquiv.refl _

/-- Transport by a quasi-isomorphism `(p,q)` from `L` to `L'`. Diagram

       p
    E ---> E'
    |      |
   L|      |L'
    ↓      ↓
    F ---> F'
       q

should commute with induced kernel and cokernel maps isomorphisms. -/
@[irreducible]
def map (L : E →L[ℝ] F) (L' : E' →L[ℝ] F')
    (p : E →L[ℝ] E') (q : F →L[ℝ] F') : DetOrientation L →ₛ DetOrientation L' :=
  SignEquiv.pair (plus L) (pair L'
    (LinearOrientation.fmap (L.kerMap L' p).toLinearMap (LinearOrientation.pos _))
    (LinearOrientation.fmap (L.cokMap L' q).toLinearMap (LinearOrientation.pos _)))

/-- Complex orientation of an operator intertwining complex structures `J, J'`. -/
@[irreducible]
def complex (L : E →L[ℝ] F) (J : E →L[ℝ] E) (J' : F →L[ℝ] F) : DetOrientation L :=
  pair L (LinearOrientation.complex (L.kerMap L J).toLinearMap) (LinearOrientation.complex (L.cokMap L J').toLinearMap)

/-- Determinant orientation of a direct sum. -/
@[irreducible]
def prod (L : E →L[ℝ] F) (L' : E' →L[ℝ] F') :
    DetOrientation L →ₛ DetOrientation L' →ₛ DetOrientation (L.prodMap L') :=
  SignEquiv.pair (plus L) (SignEquiv.pair (plus L')
    (((-1 : ℤˣ) ^ ((finrank ℝ (F ⧸ L.range) : ℤ) * L'.index)) •
      pair _
        (LinearOrientation.map (L.kerProdEquiv L') (LinearOrientation.prod (LinearOrientation.pos _) (LinearOrientation.pos _)))
        (LinearOrientation.map (L.cokProdEquiv L') (LinearOrientation.prod (LinearOrientation.pos _) (LinearOrientation.pos _)))))

section Aug

variable (L : E →L[ℝ] F) (C : V →L[ℝ] F)

/-- Split coordinates on the five-term kernel/cokernel sequence when adding columns.
Here `U` identifies with the kernel of `V → coker L` and `D` with its image.
Fields map coordinates into the spaces. -/
structure ColumnSplitting (U D : Type*) [AddCommGroup U] [Module ℝ U]
    [AddCommGroup D] [Module ℝ D] where
  kernelEquiv : (L.ker × U) ≃ₗ[ℝ] (L.coprod C).ker
  columnEquiv : (U × D) ≃ₗ[ℝ] V
  cokernelEquiv : (D × (F ⧸ (L.coprod C).range)) ≃ₗ[ℝ] F ⧸ L.range
  inc (x : L.ker) : (kernelEquiv (x, 0)).val = (x.val, 0)
  proj (x : L.ker) (u : U) : (kernelEquiv (x, u)).val.2 = columnEquiv (u, 0)
  bdry (u : U) (d : D) : L.range.mkQ (C (columnEquiv (u, d))) = cokernelEquiv (d, 0)
  out (f : F) : (cokernelEquiv.symm (L.range.mkQ f)).2 = (L.coprod C).range.mkQ f

/-- Formula in given coordinates. -/
@[irreducible]
def ColumnSplitting.augment {L : E →L[ℝ] F} {C : V →L[ℝ] F}
    {U D : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup D] [Module ℝ D]
    (s : ColumnSplitting L C U D) : DetOrientation L →ₛ LinearOrientation V →ₛ DetOrientation (L.coprod C) :=
  SignEquiv.pair
    (pair L (LinearOrientation.pos _) (LinearOrientation.map s.cokernelEquiv (LinearOrientation.prod (LinearOrientation.pos _) (LinearOrientation.pos _))))
    (SignEquiv.pair (LinearOrientation.map s.columnEquiv (LinearOrientation.prod (LinearOrientation.pos _) (LinearOrientation.pos _)))
      (((-1 : ℤˣ) ^ (finrank ℝ (F ⧸ L.range) * finrank ℝ U)) •
        pair (L.coprod C) (LinearOrientation.map s.kernelEquiv (LinearOrientation.prod (LinearOrientation.pos _) (LinearOrientation.pos _))) (LinearOrientation.pos _)))

open Classical in
/-- Add columns `C` with oriented finite-dimensional parameter space `V`, obtaining a
determinant orientation of `(x,v) ↦ L x + C v`.

Use any compatible splitting (see `ColumnSplitting`) of

`0 → K → K' → V → Q → Q' → 0`,

where `K,Q` are kernel, cokernel of `L` and primes denote the operator after adding columns.
Write this splitting as `K' = K × U`, `V = U × D`, `Q = D × Q'`. Use the kernel and cokernel
orientations given by ordered products with the orientation on `V` the corresponding product.
Then `augment` matches determinant orientations given by these kernel and cokernel orientations,
up to sign `(-1) ^ (dim Q * dim U)`. -/
@[irreducible]
def augment : DetOrientation L →ₛ LinearOrientation V →ₛ DetOrientation (L.coprod C) :=
  let δ := L.range.mkQ.comp C.toLinearMap
  if h : Nonempty (ColumnSplitting L C δ.ker δ.range) then h.some.augment
  else SignEquiv.pair (plus L) (SignEquiv.pair (LinearOrientation.pos _) (plus _))

end Aug

end

end DetOrientation

end

end Yamabe.Fredholm

end

end OAI
