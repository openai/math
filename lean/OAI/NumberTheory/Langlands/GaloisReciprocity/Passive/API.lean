module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.Family
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.ShellDefs
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalModel
public import OAI.NumberTheory.Langlands.Digit.Moves

/-!
# Passive sensor API

Sensors at measurement prime `p`, coefficient prime `ℓ`, precision `m`,
temperature budget `T` (precision and budget strictly positive).
A canonical state for each input finite abelian register, with grading
properties (`FamilyOK`).

When `p = ℓ`, on any high disk of a chart above a packet, we also
construct a *wand* of physical digit states. The wand reads at any
temperature `t ≥ 0`, analytically over the disk. Reads out along
a geodesic starting at the tensor of initial input sensor with
the neutral point on a second (output) register. At low temperature
it is heating the output register; at high depth it is the state
heating "output + A(g) input", through a temperature proportional
to depth, where g is a nearest branch.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Passive

open Lab EN Digit WeightMonodromy.Lift ArithmeticIntersections.Meters

variable {ι : Type} {G : Geo finiteKit} {p : Nat.Primes}

def sensor (S : PhysicalModel p G) (ℓ m : ℕ) (T : ℝ) : Family G :=
  fun D => if p.val = ℓ then S.read D (denShell p T m D) else anchor G D.lab T

open Polynomial

structure WandOK {D E : ALab finiteKit} {M : Model p}
    {A : inertia p → ι → ℤ_[p]} {m w c k H N : ℕ}
    (S : PhysicalModel p G)
    (T t₀ : ℝ)
    (C : Chart A M m w c k H N) (Y : (Cp p)[X]) (F : (ι → ZMod (p.val^m)) →+ (D →+ E))
    (V : ℝ → Tilt p (Cp p) → DShell p (D × E)) : Prop where
  dist {z : Tilt p (Cp p)} (hz : ‖z‖ ≤ 1) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    dist (S.read (D.prod E) (V t z)) (S.read (D.prod E) (V s z)) =
      |t-s| * √(rate G E.lab)
  low {z : Tilt p (Cp p)} (hz : ‖z‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t)
      (ht' : t ≤ t₀ * (c + 3)) :
    S.read (D.prod E) (V t z) = sensor S p m T D ⊗ₑ anchor G E.lab t
  high {z : Tilt p (Cp p)} (hz : ‖z‖ ≤ 1)
      {h : ℕ} (hk : k ≤ h) (hH : h ≤ H) (hh : 1 ≤ h)
      (hd : prodDist M.roots (C.f.eval (Y.eval z.sharp)) ≤ radius p h)
      (g : inertia p)
      (hg : Nearest M.roots (C.f.eval (Y.eval z.sharp)) ((g : Gp p) • M.pi))
      {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ t₀ * (h + 1)) :
    S.read (D.prod E) (V t z) =
      push (shear E ⟨F (fun i => PadicInt.toZModPow m (A g i)), trivial⟩).symm
        (sensor S p m T D ⊗ₑ anchor G E.lab t)

structure Drawing {p : ℕ} [Fact p.Prime] (D : ALab finiteKit)
    (U : Tilt p (Cp p) → DShell p D) : Prop where
  valid {z : Tilt p (Cp p)} (hz : ‖z‖ ≤ 1) : (physical p D).valid (U z)
  movesOn {B : Study (Tilt p (Cp p))} {V} (hr : V ⊆ B.region) (ho : IsOpen V) {f}
    (hf : B.RegOn V f) (hh : ∀ z, BLine.pt z ∈ V → ‖f z‖ ≤ 1) : MovesOn B V (U ∘ f)

class SensorAPI : Prop where
  valid {p : ℕ} [Fact p.Prime] {m : ℕ} {T : ℝ} (hT : 0 < T)
    {D : ALab finiteKit} (hD : Killed (p^m) D) :
    (physical p D).valid (denShell p T m D)
  ok {p : Nat.Primes} {G : Geo finiteKit} [Control G] [Split G] (S : PhysicalModel p G)
    (hs : S.Valid 1)
    {ℓ m : ℕ} {T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    FamilyOK p ℓ m T (sensor S ℓ m T)
  wand {p : Nat.Primes} {ι : Type} [Finite ι] {D E : ALab finiteKit}
    {A : inertia p → ι → ℤ_[p]} {M : Model p} {m w c k H N : ℕ}
    {T t₀ : ℝ} (hT : 0 < T) (ht₀ : 0 ≤ t₀) (hsafe : cost p w c * t₀ ≤ T)
    (C : Chart A M m w c k H N)
    (Y : (Cp p)[X])
    (hY : ∀ z : Tilt p (Cp p), ‖z‖ ≤ 1 → ‖Y.eval z.sharp‖ < 1)
    (hi : ∀ z : Tilt p (Cp p), ‖z‖ ≤ 1 →
      prodDist M.roots (C.f.eval (Y.eval z.sharp)) ≤ radius p c)
    (F : (ι → ZMod (p.val^m)) →+ (D →+ E))
    (hD : Killed (p.val^m) D) (hE : Killed (p.val^m) E) :
    ∃ V, (∀ t : ℝ, 0 ≤ t → Drawing (D.prod E) (V t)) ∧
      ∀ {G : Geo finiteKit} (S : PhysicalModel p G),
      S.Valid 1 → WandOK S T t₀ C Y F V

end OAI.NumberTheory.Langlands.GaloisReciprocity.Passive
