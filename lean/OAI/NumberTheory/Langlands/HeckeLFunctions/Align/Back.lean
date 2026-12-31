module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Core
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BundleStrict

/-!
# Background endomorphisms and actions
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} {ι : Type}

@[expose] public section

/-- Background subalgebra on each spool, varying over normalized poses. -/
structure Back (L : T.Level) (ι : Type) where
  alg (X : L.Spool) : Subalgebra B.k (ι → X.End)

structure Back.Valid (b : Back L ι) : Prop where
  strict {X} {f} : f ∈ b.alg X → ∀ i, X.h.Strict X.h (KEnd.hom (f i))
  const {X : L.Spool} {f : X.End} : X.h.Strict X.h (KEnd.hom f) → (fun _ => f) ∈ b.alg X
  unit {X} (f : b.alg X) : (∀ i, ∃ e, X.h.StrictIso X.h e ∧ e.hom = KEnd.hom (f.val i)) →
    IsUnit f
  wr {X f} : f ∈ b.alg X → ∀ Y, (fun i => X.wr Y (f i)) ∈ b.alg (X.tensor Y)
  wl {X f} : f ∈ b.alg X → ∀ Y : L.Spool, (fun i => Y.wl X (f i)) ∈ b.alg (Y.tensor X)
  conj {X f} : f ∈ b.alg X → ∀ (Y : L.Spool) {e}, X.h.StrictIso Y.h e →
    (fun i => X.conj Y e (f i)) ∈ b.alg Y

variable {C D : Type} [CommRing C] [CommRing D] [Algebra B.k C] [Algebra B.k D]

def Back.Paints (b : Back L ι) (X : L.Spool) (ρ : ι → C →ₐ[B.k] X.End) : Prop :=
  ∀ c, (fun i => ρ i c) ∈ b.alg X

def Back.eval (b : Back L ι) (X : L.Spool) (i : ι) : b.alg X →ₐ[B.k] X.End :=
  (Pi.evalAlgHom B.k _ i).comp (b.alg X).val

namespace Back

variable {b : Back L ι} {X : L.Spool} {ρ : ι → C →ₐ[B.k] X.End}

def Paints.action (h : b.Paints X ρ) : C →ₐ[B.k] b.alg X :=
  (AlgHom.pi ρ).codRestrict _ h

lemma Paints.strict (h : b.Paints X ρ) (hb : b.Valid) (i c) :
    X.h.Strict X.h (KEnd.hom (ρ i c)) :=
  hb.strict (h _) _

lemma Paints.wr (h : b.Paints X ρ) (hb : b.Valid) (Y : L.Spool) :
    b.Paints (X.tensor Y) (fun i => (X.wr Y).comp (ρ i)) :=
  fun c => hb.wr (h c) _

lemma Paints.wl (h : b.Paints X ρ) (hb : b.Valid) (Y : L.Spool) :
    b.Paints (Y.tensor X) (fun i => (Y.wl X).comp (ρ i)) :=
  fun c => hb.wl (h c) _

lemma Paints.comp (h : b.Paints X ρ) (f : D →ₐ[B.k] C) :
    b.Paints X (fun i => (ρ i).comp f) :=
  fun c => h (f c)

end Back
end
end OAI.NumberTheory.Langlands.HeckeLFunctions.Align
