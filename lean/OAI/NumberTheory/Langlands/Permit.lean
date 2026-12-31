module

public import OAI.NumberTheory.Langlands.BlochKato.Yield
public import OAI.NumberTheory.Langlands.Reel.Encoder

/-!
# Arithmetic reading law: catalyst references
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Lab EN BlochKato

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  (C : Reel K) (k : ℕ)

/-- Use the reel's finite label stencil. -/
def Reel.stencil : Stencil (C.G k) (C.A k) where
  label := C.label k
  clopen l := (isClopen_discrete {l}).preimage (C.label k).continuous
  same a b := C.pigment k a = C.pigment k b


namespace BlochKato

/-- Free word register at precision `k`. -/
def WordFree (ℓ : ℕ) (k : ℕ) (Y : ALab finiteKit) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), Nonempty (Y ≃+ (ι → ZMod (ℓ ^ k)))

variable {C k} {ℓ : Nat.Primes} {Y Z : ALab finiteKit}

/-- Reading eligible for the bound. The table is evaluated in the
inverse label for a vertical catalyst. -/
structure Pulse.Eligible (p : Pulse (C.G k) (C.A k) Y Z)
    (D : C.Encoder ℓ) (i : Bool) (T : ℝ) : Prop where
  slot : (C.stencil k).Slot p.age
  thickness : Stencil.Thickness i p.age T
  realizes : D.Realizes k (fun g => p.read (if i then g⁻¹ else g))
  free : WordFree ℓ.val k Z

namespace Engine

variable {B : Surface (C.G k)} (E : Engine B)
  (D : ℕ → C.Encoder ℓ) (r : ℕ → ℝ)

/-- A rig granting all single-masked bounds at the indicated thicknesses. -/
structure Grants (L : ℝ) (Y : ALab finiteKit) (q : E.remote.Refs Y.lab) : Prop where
  positive : E.remote.Positive Y q
  caps (i p) : Caps Y (q i p) 0 (k * L)
  shell (i p) : ShellCaps ℓ.val L Y (q i p)
  lon (i p) : EN.lon (q i p) ≤ L * rate E.X Y.lab
  bill (i) : E.remote.bill i q ≤ L * rate E.X Y.lab
  priceMask {Z : ALab finiteKit} {N : ℕ} {i : Bool}
    {p : Pulse (C.G k) (C.A k) Y Z} (hp : p.Eligible (D N) i (r N * L)) :
    E.face p.age Z.lab ≤ E.priceMask (C.stencil k) p (E.remote.slice i q)

/-- **Arithmetic reading and pulse laws**.

The radii are to be supplied uniformly over precision.
We require the grants only at positive precision. -/
structure Permit : Prop extends YieldLaw E (C.stencil k) where
  radius_pos (N : ℕ) : 0 < r N
  grants (hk : 0 < k) {L : ℝ} (hL : 0 < L) {Y : ALab finiteKit} (hY : WordFree ℓ.val k Y) :
    ∃ q, E.Grants D r L Y q

end Engine
end BlochKato
end OAI.NumberTheory.Langlands
