module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Tests
public import OAI.NumberTheory.RankCircuits.XL.Auto.Hecke
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

/-!
# Constraints over a local prime

See `Glacier.Spec` for the concrete case, `Sect (Analytic.V p)`.
-/

variable (q : Primes)
variable (M : Type) [AddCommGroup M] [DistribMulAction GA M] [DistribMulAction GQ M]
variable (b : ℕ)

/-- Consequences of the geometry over `q`. `b` is a tolerance,
to allow working on torsion without passing to isogeny categories. -/
structure Case : Prop where
  pos : 0 < b
  /-- Unramifiedness (or with a diagonal twist at SL-level). -/
  unram (t : GLoc q) (ht : t ∈ inertia q) (x : M) (hx : Stable q GL2.det.ker x) :
    b • (hereK q (mirror q t) • loc q t • x - x) = 0
  /-- Eichler–Shimura; `frob` is an arithmetic Frobenius. -/
  es (x : M) (hx : Sph q x) :
    b • (Hec q x -
      (loc q (frob q) • x + q.val • Zq q • (loc q (frob q))⁻¹ • x)) = 0
  /-- At higher newform level: no inertia invariants of large order in `Alt`. -/
  high (n : ℕ) (hn : 2 ≤ n) (x : M) (hx : x ∈ Alt q M) (new : New q n x) :
    b • x = 0
  /-- At Iwahori new: Frobenius satisfies a quadratic on the invariants in `Alt`. -/
  quadratic (x : M) (hx : x ∈ Alt q M) (new : New q 1 x) :
    let y := loc q (frob q) • x - Up q x
    b • (loc q (frob q) • y - q.val • Up q y) = 0
  /-- Mazur-principle map from Iwahori invariants in `Alt` to spherical level,
  with graph-kernel relation. -/
  mazur : ∃ f : M → M, Runoff q f ∧
    ∀ x ∈ Alt q M, New q 1 x → f x = 0 →
      b • (loc q (frob q) • x - q.val • Up q x) = 0
  /-- First principal level: wild bound. -/
  wild (t : GLoc q) (ht : t ∈ North.wild q) (x : M) (hx : Stable q (ball q 1) x) :
    spill q t (spill q t x) = 0
  /-- First principal level: compatibility between K-type and tame inertia,
  phrased as an implication between split- and nonsplit-torus norm constraints. -/
  dl : ∃ t : Kq q, orderOf (GL2.map PadicInt.toZMod t) = q.val ^ 2 - 1 ∧
    ∀ x : M, Stable q (ball q 1) x →
      (∀ k, downstream q (hereK q k • x) = 0) →
      b • echoTame q t (q.val + 1) x = 0
