module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tag
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ArborCanopy
public import OAI.NumberTheory.Langlands.AG.Equiv

/-!
# Shop

We may adjust one or more of the lanes of a reading station. The geometry
is recorded by a pass in the canopy (strict pullback to full level), but
the matrix of the adjustment in the given frames should be defined over
the level below. A fee certificate is required, also for a class defined
below.

The output is through the same formalism as a desk price tag, with the
price correction subtracted.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open _root_.CategoryTheory AG Space _root_.OAI.NumberTheory.Langlands.Witt Cable Hasse
open scoped TensorProduct

variable {R : Roster} {S : Shape R}
  {X : Space R.k} {G : GD X}
  {l : ℕ∞} {f : X ⟶ S.atlas l} (F : G.Map (S.gd l) f)
  {n : ℕ} {E : Type}

structure Stock (a : Socket R.p (canopyGd F) n E) (m : ℕ) where
  socket : Socket R.p (canopyGd F) n E
  pass : Pass a socket
  matrix {A : R.Alg} [PerfectRing A R.p] : X A → Gauge n E (Laurent R.p A)
  cost : EPic G
  narrow : pass.Narrow m
  T_eq {A : R.Alg} [PerfectRing A R.p] (y : canopy f A) :
    pass.T y = matrix ((canopy.down f).app y)
  clerk : pass.Clerk (1 ⊗ₜ[ℤ] EPic.pull (canopy.downMap F) cost)

instance {a : Socket R.p (canopyGd F) n E} {m} : One (Stock F a m) where
  one := {
    socket := a
    pass := Pass.refl a
    matrix := fun _ => 1
    cost := 0
    narrow := Pass.narrow_refl.mono (Nat.zero_le _)
    T_eq := fun _ => rfl
    clerk := by rw [map_zero, TensorProduct.tmul_zero]; exact .refl a }

variable (i : R.I) {a : Option (S.profile i).Aux} (d : (S.profile i).Desk a)

/-- An adjusted reading station on the canopy. -/
structure Shop (m : ℕ) where
  lane (j) : Stock F (((S.harness i d).pull (canopy.highMap F)).socket j) m

namespace Shop

variable {F i d} {m : ℕ} (s : Shop F i d m) (D : ℕ)
  (r : ((S.profile i).spec a).shelf (Fin n))
  {A : R.Alg} [PerfectRing A R.p]

def cost : EPic G :=
  ∑ j, (s.lane j).cost

def matrix (x : X A) :=
  fun j => (s.lane j).matrix x

/-- The new voucher, used for low point x and full lift y. -/
def voucher (x : X A) (y : S.atlas ⊤ A) :=
  (S.profile i).transcript R.σ D (S.detail i y) d (s.matrix x)

def wallet (x : X A) (y : S.atlas ⊤ A) :=
  r.pair D (s.voucher D x y)

structure Receipt {b : ℕ} (v : Vein G (Sig b n)) : Prop where
  level : 1 ≤ l
  valid : v.Valid
  horiz : v.horiz = EPicR.pull F (EPicR.pull (S.forgetMap level) (S.deskClass i d)) -
      RealCoeff.of s.cost
  narrow {A : R.Alg} [PerfectRing A R.p] (x : X A) (y : S.atlas ⊤ A)
      (e : f.app x = (S.forget le_top).app y) (j) :
    (s.voucher D x y j).Bounded (D * (m + S.thickness i + m) : ℕ)
  margin {A : R.Alg} [PerfectRing A R.p] (x : X A) (y : S.atlas ⊤ A)
      (e : f.app x = (S.forget le_top).app y) :
    (s.wallet D r x y).Margin b
  hasSig {A : R.Alg} [PerfectRing A R.p] [IsDomain A] (ha : IsField A)
      (x : X A) (y : S.atlas ⊤ A) (e : f.app x = (S.forget le_top).app y) :
    (s.wallet D r x y).HasSig (v.sig (point x ⊥))
  price (A : ValEnv R.k) [PerfectRing A.R R.p] [PerfectRing A.K R.p]
      (x : X A.R) (y : S.atlas ⊤ A.R) (e : f.app x = (S.forget le_top).app y) :
    ∃ z : (s.wallet D r x y).Price (v.sig (point x ⊥)) (fun t => A.val (A.ι t)),
      z.budget.normal = v.pay A x

end Shop

class ShopAPI (R : Roster) : Prop where
  sell {S : Shape R}
    {X : Space R.k} {G : GD X} [PerfectLocal R.p X] [PerfectLocal R.p G.arr]
    {D b ℓ m n : ℕ} {f : X ⟶ S.atlas ℓ} {F : G.Map (S.gd ℓ) f}
    {i : R.I} {a : Option (S.profile i).Aux} {d : (S.profile i).Desk a}
    (s : Shop F i d m) (r : ((S.profile i).spec a).shelf (Fin n))
    (h : Sale R D b ℓ (D * (m + S.thickness i + m))) :
    ∃ v : Vein G (Sig b n), s.Receipt D r v

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
