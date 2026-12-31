module

public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Probe
public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Expansion

/-!
# Integral models

A split-representation model functorial over a chosen base enables
computation on non-local cells, by checking on local probes.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

open Step Step.Edge Gauge _root_.Matrix

variable {n : ℕ} {E I : Type} [DecidableEq E] [Fintype I] [DecidableEq I]

/-- A split representation over a base ring, with a weight basis. -/
structure Reel (w : Weights n E I) (O : Type) [CommRing O] where
  rep {R : Type} [CommRing R] (f : O →+* R) : Gauge n E R →* Matrix I I R
  natural {R S : Type} [CommRing R] [CommRing S] (f : O →+* R)
    (g : R →+* S) (x : Gauge n E R) :
    rep (g.comp f) (Gauge.map g x) = g.mapMatrix (rep f x)
  peg_law {R : Type} [CommRing R] (f : O →+* R) (e : E) (k : Fin n) (u : Rˣ) :
    rep f (peg e k u) = diagonal (fun i => (u ^ w i e k).val)

namespace Reel

variable {w : Weights n E I} {O : Type} [CommRing O] (L : Reel w O)
  (C : Cell) (f : O →+* C.A)

def beam (L : Reel w O) (C : Cell) (f : O →+* C.A) : Beam w C where
  whole := L.rep f
  generic := L.rep (C.ι.comp f)
  map := L.natural f C.ι
  peg_law := L.peg_law _

variable {C} {D : Cell} (p : C.Probe D) {s : Stroke n E}

lemma gauge_map {m : I → ℤ} (h : (L.beam C f).Stable s m)
    (h' : (L.beam D (p.a.comp f)).Stable s m)
    (x : s.step.Edge C.t) :
    h'.gauge (Edge.map p.a p.tag x) = p.a.mapMatrix (h.gauge x) := by
  ext i j
  apply D.inj
  change _ = D.ι (p.a (h.gauge x i j))
  rw [h'.gauge_eq, p.generic, h.gauge_eq, map_mul, p.pow,
    src_map]
  have hh : (L.beam D (p.a.comp f)).whole (Gauge.map p.a (src x)) =
      p.a.mapMatrix ((L.beam C f).whole (src x)) :=
    L.natural f p.a _
  rw [hh, ← p.generic]
  rfl

lemma fee_map (j : Expansion I) (h : j.Stable (L.beam C f) s)
    (h' : j.Stable (L.beam D (p.a.comp f)) s)
    (x : s.step.Edge C.t) :
    Units.map p.r.toMonoidHom (h.fee x) = h'.fee (Edge.map p.a p.tag x) := by
  apply Units.ext
  change p.r (h.fee x).val = _
  rw [h.fee_val, h'.fee_val, p.r.map_det]
  congr 1
  ext i j
  change p.r (C.ρ (h.late.gauge x i j)) = D.ρ (h'.late.gauge _ i j)
  rw [← p.special, L.gauge_map f p h.late h'.late]
  rfl

variable (C s)

/-- Billing theorem for stable expansions on a reel, whether or not
the cell is local. -/
theorem fee_eq [Fintype E] (splitOne : SplitsOne C.A)
    (j : Expansion I)
    (stable : ∀ D g, j.Stable (L.beam D g) s) :
    (stable C f).fee =
      ((j.bill s w).voice s.step).comp (Edge.map C.ρ C.red) := by
  apply MonoidHom.ext; intro x
  apply Units.ext
  apply C.separate
  intro D _ p
  have splitOne' : SplitsOne D.A := splitOne.map p.a
  have h := L.fee_map f p j (stable C f) (stable D _) x
  rw [(stable D _).local_fee splitOne', MonoidHom.comp_apply,
    p.edge, ← voice_map] at h
  exact congrArg Units.val h

end Reel

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
