module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RealAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Pi

/-! # API specification: invariances and products -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

/-- Structural laws at any valid datum. -/
structure StructuralLaws
    {ι B : Type} [Fintype ι] [AddCommGroup B]
    {M : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}
    (w : ℝ) (m : Msg ι B M) (J : Mark ι B D) (T : ℝ) (x : State H D.lab) : Prop where
  relabel {M' : Lab finiteKit} (e : M.Gate M') :
    OK w (m.pull e.symm) J T x ∧
    compress (m.pull e.symm) J T x = push e (compress m J T x) ∧
    cost (m.pull e.symm) J T x = cost m J T x
  pad (P : Lab finiteKit) :
    let m' := m.pull (M' := M.prod P) Prod.fst
    OK w m' J T x ∧
    compress m' J T x = compress m J T x ⊗ₑ 0 ∧ cost m' J T x = cost m J T x
  precision {D' : ALab finiteKit} {J' : Mark ι B D'} {x' : State H D'.lab}
      (valid : J'.Valid) (refine : Refines J' J T x' x) :
    OK w m J' T x' ∧
    compress m J' T x' = compress m J T x ∧ cost m J' T x' = cost m J T x
  tags {B' : Type} [AddCommGroup B'] (e : B ≃+ B') :
    let m' := m.push (LinearEquiv.refl _ _) e
    let J' := J.push (LinearEquiv.refl _ _) e
    OK w m' J' T x ∧
    compress m' J' T x = compress m J T x ∧ cost m' J' T x = cost m J T x

class StructuralAPI : Prop where
  structural {ι B : Type} [Fintype ι] [AddCommGroup B] [Finite B]
    {M : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}
    {w : ℝ} {m : Msg ι B M} {J : Mark ι B D} {T : ℝ} {x : State H D.lab} :
    OK w m J T x → StructuralLaws w m J T x
  pi {I : Type} [Fintype I]
    {ι B : I → Type} [∀ i, Fintype (ι i)] [∀ i, AddCommGroup (B i)] [∀ i, Finite (B i)]
    {M : I → Lab finiteKit} {D : I → ALab finiteKit}
    {m : ∀ i, Msg (ι i) (B i) (M i)} {J : ∀ i, Mark (ι i) (B i) (D i)}
    {H : Geo finiteKit} {x : ∀ i, State H (D i).lab} {w T : ℝ}
    (good : Good H w) (nonneg : 0 ≤ T) (ordinary : ∀ i, (m i).smooth = none)
    (ok : ∀ i, OK w (m i) (J i) T (x i)) :
    let z := tensPi (.fpi _) x
    OK w (Msg.pi m) (Mark.pi J) T z ∧
    compress (Msg.pi m) (Mark.pi J) T z =
      tensPi (.fpi M) (fun i => compress (m i) (J i) T (x i)) ∧

    cost (Msg.pi m) (Mark.pi J) T z = ∑ i, cost (m i) (J i) T (x i)

lemma OK.structural [StructuralAPI]
    {ι B : Type} [Fintype ι] [AddCommGroup B] [Finite B]
    {M : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}
    {w : ℝ} {m : Msg ι B M} {J : Mark ι B D} {T : ℝ} {x : State H D.lab}
    (h : OK w m J T x) :
    StructuralLaws w m J T x := StructuralAPI.structural h

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
