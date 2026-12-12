module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.HilbertWindows

/-!
# Approximation statement: prescribed lifts and packets

Packet assertion on arbitrary affine charts, in both *Arithmetic estimates* and *p-adic Schanuel*.
The affine algebra can be any integral chart generically finite
over affine space (over an arbitrary number field).
Requests are simultaneous at **all** embeddings,
each request just a subset meeting the fibers over the disk
(over one embedding).
This stronger statement is convenient both for using the packet
estimates and to avoid analytic prerequisites.

In particular:

* Given a finite étale cover over an open (not necessarily affine),
  use over **any** nonempty principal open in affine space on which
  it is defined.
* Any section over the disk restricts to this principal open on
  the target and source; its image makes a request (since the chart
  is the full preimage).
* The request can even be a discontinuous choice.
* Arbitrary dense opens allowed: you can specify a nonzero
  scalar in the affine algebra for the point to avoid its zeros.
  Also you can specify a dense open in the base via an extra
  polynomial over an arbitrary number field.
* Thus no need for the open to contain the disk or for the map
  to be étale on the whole disk; no difference for covers
  on projective opens.
* In the same way handles dominant generically finite maps.
  Use ‘generically finite of degree e’ in the sense: over a
  dense principal open in affine space, finite with generic rank e.

This builds on the proof of the return bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

variable {σ F E T : Type}

/-- Generic degree of an affine map to affine space, via
module rank. Used with requirement degree > 0, thus dominant
and of finite rank. -/
def sheetDegree (E : Type) [Field E] [CommRing T] [Algebra E T] (coord : σ → T) : ℕ :=
  letI := (MvPolynomial.aeval (R := E) coord).toRingHom.toAlgebra
  Module.finrank (MvPolynomial σ E) T

/-- A closed point of an affine variety. We retain its
projection to the number field for specifying packets. -/
structure Sample (E T : Type) [Field E] [CommRing T] [Algebra E T] where
  L : Type
  [field : Field L]
  [nf : NumberField L]
  [alg : Algebra E L]
  point : T →ₐ[E] L
  onto : Function.Surjective point

attribute [instance] Sample.field Sample.nf Sample.alg

variable [Field F]

section
variable [Field E] [CommRing T] [Algebra E T]

/-- A request: a subset meeting every nonempty fiber over the
specified embedding and disk point. -/
def Requests (disk : Set (σ → F)) (coord : σ → T)
    (emb : E →+* F) (S : Set (T →+* F)) : Prop :=
  ∀ t : T →+* F, t.comp (algebraMap E T) = emb → t ∘ coord ∈ disk →
    ∃ u ∈ S, u.comp (algebraMap E T) = emb ∧ u ∘ coord = t ∘ coord

def Sample.packet (s : Sample E T) (emb : E →+* F)
    (S : Set (T →+* F)) : Set (s.L →+* F) :=
  {τ | τ.comp (algebraMap E s.L) = emb ∧ τ.comp s.point.toRingHom ∈ S}

/-- Fraction relative to the base degree, simultaneously for all
requests. Also the base height estimate. -/
structure Sample.Gives (s : Sample E T) (disk : Set (σ → F))
    (coord : σ → T) (H r : ℝ) : Prop where
  height : 1 + Arith.affineHeight (s.point ∘ coord) ≤ H
  count (emb : E →+* F) (S : Set (T →+* F))
      (h : Requests disk coord emb S) :
    r / sheetDegree E coord ≤
      ((s.packet emb S).ncard : ℝ) / Module.finrank E s.L
end

/-- Packet property of a disk. -/
def Packets (disk : Set (σ → F)) (H r : ℝ) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (T : Type)
    [CommRing T] [IsDomain T] [Algebra E T] [Algebra.FiniteType E T]
    (coord : σ → T), 0 < sheetDegree E coord →
    ∀ f : T, f ≠ 0 →
      ∃ s : Sample E T, s.Gives disk coord H r ∧ s.point f ≠ 0

/-- Can also avoid zeros in the base over a number field under
all embeddings. Thus each requested sheet can be replaced with
its restriction over this further dense open: composing a packet
embedding with the point still lands in that restriction. -/
def ExtraAvoidance : Prop :=
  ∀ (σ F : Type) [Field F] [CharZero F]
    (disk : Set (σ → F)) (H r : ℝ), Packets disk H r →
    ∀ (E : Type) [Field E] [NumberField E] (T : Type)
      [CommRing T] [IsDomain T] [Algebra E T] [Algebra.FiniteType E T]
      (coord : σ → T), 0 < sheetDegree E coord →
      ∀ f : T, f ≠ 0 →
        ∀ (N : Type) [Field N] [NumberField N]
          (P : MvPolynomial σ N), P ≠ 0 →
          ∃ s : Sample E T, s.Gives disk coord H r ∧ s.point f ≠ 0 ∧
            ∀ (τ : s.L →+* F) (ν : N →+* F),
              MvPolynomial.eval₂ ν (τ ∘ s.point ∘ coord) P ≠ 0

def PacketBridge : Prop :=
  ∀ (σ : Type) [Fintype σ] (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
    (disk : Set (σ → F)) (H r : ℝ),
    Window disk H r → Packets disk H r

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
