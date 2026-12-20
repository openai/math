module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Tests
public import OAI.NumberTheory.RankCircuits.XL.Auto.Hecke
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

open Auto.GL2

variable (q : Primes)

/-- Combined inertia and corresponding top-left diagonal action. -/
def double {M : Type*} [SMul GA M] [SMul GQ M]
    (t : GLoc q) (x : M) : M :=
  hereK q (mirror q t) • loc q t • x

def arm : GA := hereG q (diagA (uniformizer q))

variable (M : Type) [AddCommGroup M] [DistribMulAction GA M] [DistribMulAction GQ M]

/-- Intermediate abstraction for deriving `Case`. We ask for residue
read `r`, a Cartier group `C`, and a graph group `J` with
edge read `d` (defined globally for convenience). A Cartier vector
is in the graph group if all K-translates have zero residue read.
A graph vector is zero if all K-translates have zero edge read.
`φ` here is an auxiliary Frobenius lift. -/
structure Model where
  b : ℕ
  pos : 0 < b
  φ : GLoc q
  isFr : φ * (frob q)⁻¹ ∈ inertia q
  C : AddSubgroup M
  J : AddSubgroup M
  R : Type
  D : Type
  [rAdd : AddCommGroup R]
  [dAdd : AddCommGroup D]
  r : M →+ R
  d : M →+ D

  r_detect (x : M) : x ∈ C → (∀ k, r (hereK q k • x) = 0) → x ∈ J
  r_upper (x : M) (z) : r (hereG q (upper z) • x) = r x
  r_double (x : M) (t) : t ∈ inertia q → r (double q t x) = r x
  r_fr (x : M) : r ((arm q)⁻¹ • loc q φ • x) = q.val • r x

  j_shift {x : M} : x ∈ J → ∀ g : GA, g • x ∈ J
  j_loc {x : M} : x ∈ J → ∀ t, loc q t • x ∈ J

  d_detect (x : M) : x ∈ J → (∀ k, d (hereK q k • x) = 0) → x = 0
  d_turn (x : M) : x ∈ J → d (hereG q turn • x) = - d x
  d_manin (x : M) : x ∈ J → ∀ z w, z*w = 1 →
    d (hereG q (upper z) • x) + d (hereG q (lower w) • x) = d x
  d_double (x : M) : x ∈ J → ∀ t, t ∈ inertia q → d (double q t x) = d x
  d_fr (x : M) : x ∈ J → d ((arm q)⁻¹ • loc q φ • x) = q.val • d x

  spherical (x : M) : Stable q det.ker x → b • x ∈ C
  differences : Alt q M ≤ C
  wild (t) : t ∈ North.wild q → ∀ (x : M), Stable q (ball q 1) x →
    spill q t x ∈ C

  band : Kq q
  band_order : orderOf (GL2.map PadicInt.toZMod band) = q.val ^ 2 - 1
  torus (x : M) : Stable q (ball q 1) x → echoTame q band (q.val + 1) x ∈ C

  lower : M → M
  runoff : Runoff q lower
  match_lower (x : M) : Shallow q x → r (lower x) = b • r x

attribute [instance] Model.rAdd Model.dAdd
