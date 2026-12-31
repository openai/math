module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Label
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Span
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Campus.World

/-!
# Extracted residue table format
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ArithmeticIntersections

open Filter Topology

variable {t : Terrain} {R : Type} [CommRing R] {W : Campus t}

def listen {A : Type} (D : Desk t) (x : Label D.S.Single A) (p j) :=
  x.push (((D.read p j).hom Packet.Mat.one).toBoundedLatticeHom)

structure Loud {A : Type} (c : Nat.Primes → ℤ → R) (k : A → A → R)
    (D : Desk t) (x : Label D.S.Single A) : Prop where
  comm (p j) : (listen D x p 0).Comm (listen D x p j)
  play (p : t.good) (j b d) : D.read p 0 (x.atom b) ⊓ D.read p j (x.atom d) ≠ ⊥ →
    c p j = k b d

def beat {A : Type} (D : Desk t) (x : Label D.S.Single A) (p j) :=
  ⨆ b, D.read p 0 (x.atom b) ⊓ D.read p j (x.atom b)

/-- Finite alphabet residue station with synchronized beat and horizon independence. -/
structure Setlist (c : Nat.Primes → ℤ → R) (r : ℕ) (W : Campus t) where
  A : Type
  [finite : Finite A]
  [live : Nonempty A]
  k : A → A → R
  symm (b d) : k b d = k d b
  small : size R (Set.range k) ≤ Nat.card R ^ r
  D : W.Kiosk
  x : Label D.S.Single A
  loud : Loud c k D.toDesk x
  pos (b) : 0 < rk (x.atom b)
  sync (E : W.Kiosk) (l r : D.Push E) (h : Desk.Fusion l r) (p j) :
    l.w p (beat D.toDesk x p j) = r.w p (beat D.toDesk x p j)
  probe : Ultrafilter ℤ
  large : (probe : Filter ℤ) ≤ atTop
  iid (b d) (f : Nat.Primes → ℝ)
    (hf : ∀ p : t.good, f p = rk (D.read p 0 (x.atom b) ⊓ D.read p 1 (x.atom d)))
    (u v : ℝ) (h : u < v) (w : v - u ≤ t.L) :
    Tendsto (fun n => ∑ p ∈ Fwd.primesIn t.good u v n, Fwd.weightP p * f p)
      probe (𝓝 ((v-u) * (rk (x.atom b) * rk (x.atom d))))

attribute [instance] Setlist.finite Setlist.live

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
