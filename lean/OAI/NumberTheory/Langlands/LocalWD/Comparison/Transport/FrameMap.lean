module

public import OAI.NumberTheory.Langlands.LocalWD.Comparison.FrameExists
public import OAI.NumberTheory.Langlands.WD.Map
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Transport of comparison frames

With fixed Galois and Weil groups. For use with coefficient change,
and change of period embedding.
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD.Comparison

open Module Filter Matrix

variable {k k' G W S S' : Type} [Field k] [Field k'] [CommRing S] [CommRing S']
  [Algebra k S] [Algebra k' S']
  (C : Comparison k G W S) (C' : Comparison k' G W S')

structure Transport (σ : k →+* k') where
  ψ : S →+* S'
  alg (x : k) : ψ (algebraMap k S x) = algebraMap k' S' (σ x)
  j : C'.J → C.J
  small : Tendsto j C'.small C.small
  τ (i) : C.τ (j i) = C'.τ i
  t (i x) : ψ (C.t (j i) x) = C'.t i (ψ x)
  π (w) : C.π w = C'.π w
  s (w x) : ψ (C.s w x) = C'.s w (ψ x)
  d (x) : ψ (C.d x) = C'.d (ψ x)

variable [Group G] [Group W] [TopologicalSpace W] [WeilDegree W] [CharZero k] [CharZero k']
  {C C'} {σ : k →+* k'} {X : FRep k G} {D : WD k W}

namespace Transport

private theorem raw (T : C.Transport C' σ) (F : C.Frame X D)
    {X' : FRep k' G} {D' : WD k' W} (b : Basis F.m k' X') (c : Basis F.n k' D')
    (hb : ∀ g, mat S' b b (X'.ρ g) = (mat S F.b F.b (X.ρ g)).map T.ψ)
    (hc : ∀ w, mat S' c c (D'.r.ρ w) = (mat S F.c F.c (D.r.ρ w)).map T.ψ)
    (hN : mat S' c c D'.N = (mat S F.c F.c D.N).map T.ψ) : C'.HasFrame X' D' := by
  exact ⟨{
    m := F.m
    n := F.n
    b := b
    c := c
    Y := F.Y.map T.ψ
    inv := F.inv.map T.ψ
    smooth := by
      filter_upwards [T.small.eventually F.smooth] with i hi
      have : (F.Y.map (C.t (T.j i))).map T.ψ = (F.Y.map T.ψ).map (C'.t i) :=
        Matrix.ext fun _ _ => T.t _ _
      rw [hb, ← T.τ, ← this, ← Matrix.map_mul, hi]
    weil := fun w => by
      have : (F.Y.map (C.s w)).map T.ψ = (F.Y.map T.ψ).map (C'.s w) :=
        Matrix.ext fun _ _ => T.s _ _
      rw [hb, hc, ← T.π, ← this, ← Matrix.map_mul, ← Matrix.map_mul, F.weil]
    mono := by
      have : (F.Y.map C.d).map T.ψ = (F.Y.map T.ψ).map C'.d :=
        Matrix.ext fun _ _ => T.d _
      rw [hN, ← this, ← Matrix.map_mul, F.mono]
  }⟩

theorem id {S'' : Type} [CommRing S''] [Algebra k S''] {C'' : Comparison k G W S''}
    (T : C.Transport C'' (RingHom.id k)) (h : C.HasFrame X D) : C''.HasFrame X D := by
  obtain ⟨F⟩ := h
  exact T.raw F F.b F.c
    (fun _ => Matrix.ext fun _ _ => (T.alg _).symm)
    (fun _ => Matrix.ext fun _ _ => (T.alg _).symm)
    (Matrix.ext fun _ _ => (T.alg _).symm)

open Algebra.TensorProduct in
theorem map (T : C.Transport C' σ) (h : C.HasFrame X D) :
    C'.HasFrame (X.map σ) (D.map σ) := by
  obtain ⟨F⟩ := h
  let := σ.toAlgebra
  change C'.HasFrame (X.baseChange k') (D.baseChange k')
  have hh {U n : Type} [AddCommGroup U] [Module k U] [Fintype n] [DecidableEq n]
      (b : Basis n k U) (u : End k U) :
      mat S' (basis k' b) (basis k' b) (u.baseChange k') = (mat S b b u).map T.ψ := by
    change (LinearMap.toMatrix _ _ _).map _ = _
    rw [LinearMap.toMatrix_baseChange]
    exact Matrix.ext fun _ _ => (T.alg _).symm
  exact T.raw F (basis k' F.b) (basis k' F.c)
    (fun _ => hh _ _) (fun _ => hh _ _) (hh _ _)

end Transport
end OAI.NumberTheory.Langlands.LocalWD.Comparison
