module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketTag
public import OAI.NumberTheory.Transcendence.Deep.N.Cloud
public import OAI.NumberTheory.Transcendence.Deep.Gauss.Cusp

/-!
# Cancellation

Interface to the vertical arithmetic estimate in §B of paper 1.
At each event, test the raw reader on the ε-warped vertical shift.
There are two inputs, the continuous reading and the value taken from
the torsion marking; one needs their sum to be bounded.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

open Curves L Deep Matrix

variable {T U F : Type} [Fintype T] [DecidableEq T] [Fintype U] [Fintype F] [DecidableEq F]

structure Decaying (p : ℕ) [Fact p.Prime] (C : Core T F) : Prop where
  line : PX.DecaysLine p C.line
  rd (i) : PX.Decays p (C.rd i)
  wd (i) : PX.Decays p (C.wd i)

/-- Deformed vector with shifted free coordinates. -/
def Warp.vector {R : Type} [CommRing R] (W : Warp T U) (b : T → ℚ) (ι : ℚ →+* R)
    (shift : F ⊕ U → R) (ε : R) : F ⊕ T → R :=
  Sum.elim (shift ∘ Sum.inl) (W.z b ι (shift ∘ Sum.inr) ε)

namespace Tag

variable {C : Core T F} {p : ℕ} [Fact p.Prime] {m : ℕ} (t : Tag C p m)
variable (W : Warp T U) {l : ℕ} (g : Cloud p l t.A (F ⊕ U))

def reading (ω : g.Event) : g.R :=
  (fun i => g.scalar ω (PX.eval p (C.rd i))) ⬝ᵥ
    W.vector t.b (algebraMap ℚ g.R) (g.shift ω) (g.ev ω Polynomial.X)

structure Cancels (c : ℕ) : Prop where
  decays (r) : PX.DecaysCusp p (t.mark.J r)
  cancels (ω : g.Event) :
    ∃ r : ZMod (p^m),
      (∀ r', g.ev ω (Polynomial.C (PX.evalCusp p (t.mark.J r'))) = if r' = r then 1 else 0) ∧
      ‖t.reading W g ω + algebraMap ℚ g.R (QZ.rep (QZ.ofZMod _ r))‖ ≤ c

lemma Cancels.mono {t : Tag C p m} {W : Warp T U} {g : Cloud p l t.A (F ⊕ U)} {c c' : ℕ}
    (h : t.Cancels W g c) (h' : c ≤ c') : t.Cancels W g c' where
  decays := h.decays
  cancels ω :=
    let ⟨r, hr, hr'⟩ := h.cancels ω
    ⟨r, hr, hr'.trans (by gcongr)⟩

end Tag

end OAI.NumberTheory.Transcendence.MumfordTate.B
