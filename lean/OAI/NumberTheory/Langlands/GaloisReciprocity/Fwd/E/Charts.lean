module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Cast
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.PeelAPI

/-!
# Chart API

1. On dry slots (medium geometry), a one-marker cast with singleton calibration.
2. On visits with apertural addressing, fixed-prime cast and joint response
   description even in a basis at variable pitch.
3. Thus joint response transfer by comparing rates in that basis.

The last is applied after a dyadic epoch selection; our statements need not know
about the apertures or epochs themselves.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

open Response

variable {f : Farm P U} {y : f.State} {n : ℕ}

def Station.reach (e : Station P) (j : ℤ) := |j| ≤ (e.m : ℤ)^72

def Farm.Reach (f : Farm P U) (d : I → ℤ) := ∀ᶠ i in U.f, (f i).reach (d i)

namespace Visit

/-- Pitch addresses relative to a reference viewing slot. -/
structure Route (v : Visit y) where
  pitch : ∀ i, v.pane i → ℤ → (f i).g.Addr

namespace Route

open Probability.Langlands

variable {v : Visit y} (r : v.Route)

def addr (d : I → ℤ) : v.Addr := fun i a => r.pitch i a (d i)

def Tracks (p : Nat.Primes) : Prop :=
  ∀ᶠ i in U.f, ∀ a : v.pane i,
    ∃ (t : ℝ) (β φ : P.G (f i).m), IsConj (P.step (f i).m p) φ ∧
      ∀ j : ℤ, (f i).reach j →
        Packet.mesh (f i).m (Packet.shift t p j) ((f i).stamp (r.pitch i a j)) ∧
        (f i).code (r.pitch i a j) = β * φ^j

variable {p : Nat.Primes}

/-- Price of the full deep-sheet direction (before plain compensation). -/
def rate (d : I → ℤ) (e : P.Idx p ↪ Fin n) (Q : Cov.Point (Fin n)) (i : I) : ℝ :=
  (v.date i).rate (wireLevel n) .low
    (fun a t => (f i).row .low (r.pitch i a (d i + t.val))) e Q

/-- Ingress in pitched coordinates, with rates formula for joint response in
    a (limiting) basis even at variable pitch. -/
structure Charts (c : Cast v n (P.V p)) : Prop where
  focus (j) : c.Focus (r.addr (fun _ => j)) (P.v p j)
  rate (d : I → ℤ) (hd : ∀ t : P.Idx p, f.Reach (fun i => d i + t.val))
    (e : P.Idx p ↪ Fin n)
    (b : Module.Basis (P.Idx p) ℂ (P.V p))
    (hb : ∀ t, Tendsto (fun i => P.v p (d i + t.val)) U.f (𝓝 (b t))) (Q) :
    Tendsto (fun i => r.rate d e Q i - r.rate d e 1 i) U.f
      (𝓝 (((c.engine.graph .low).ep b (axis ∘ e)).busemann c.engine.p
        ((c.engine.bath .low).pt Q)))

end Route
end Visit

class ChartsAPI : Prop where
  dry {P : Seed} {I : Type} {U : UFrame I} {f : Farm P U} (hf : f.Fit) {y : f.State}
    (hy : f.Tuned y) {B} (hb : f.Medium B) {n : ℕ} (hn : 2 ≤ n) :
    ∃ c : Cast (f.dry y B) n ℂ, c.Focus (fun _ a => a) 1 ∧ c.engine.Wake 1
  journey {P : Seed} {I : Type} {U : UFrame I} {f : Farm P U} (hf : f.Fit) {y : f.State}
    {v : Visit y} (hv : v.Good) {p} (hp : p ∈ P.sig.good) {r : v.Route} (hr : r.Tracks p)
    {n : ℕ} (hn : 2 ≤ n) (hsize : P.r p < n) :
    ∃ c : Cast v n (P.V p), r.Charts c
  common {P : Seed} {I : Type} {U : UFrame I} {f : Farm P U} {y : f.State}
    {n : ℕ} {p} (hp : p ∈ P.sig.good) {v w : Visit y} {r : v.Route} {s : w.Route}
    {c : Cast v n (P.V p)} {c' : Cast w n (P.V p)}
    (hc : r.Charts c) (hc' : s.Charts c')
    (d : I → ℤ) (hd : ∀ t : P.Idx p, f.Reach (fun i => d i + t.val))
    (e : P.Idx p ↪ Fin n)
    (h : ∀ Q, Tendsto (fun i => r.rate d e Q i - s.rate d e Q i) U.f (𝓝 0)) :
    Rigidity.Common (c.engine.graph .low) (c'.engine.graph .low)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
