module

public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Cell
import Mathlib.RingTheory.LocalProperties.Submodule

/-!
# Probing a cell by local cells
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

namespace Cell

structure Probe (C D : Cell) where
  a : C.A →+* D.A
  k : C.K →+* D.K
  r : C.R →+* D.R
  tag : a C.t = D.t
  generic x : D.ι (a x) = k (C.ι x)
  special x : D.ρ (a x) = r (C.ρ x)

lemma Probe.pow {C D : Cell} (p : Probe C D) (z : ℤ) :
    p.k (C.pow z) = D.pow z := by
  have h : Units.map p.k.toMonoidHom C.u = D.u := by
    apply Units.ext
    change p.k C.u.val = _
    rw [← C.invt, ← p.generic, p.tag, D.invt]
  exact congrArg Units.val ((map_zpow (Units.map p.k.toMonoidHom) C.u z).trans
    (congrArg (· ^ z) h))

open Localization

/-- Equality on the residual ring can be tested on local probes. -/
lemma separate (C : Cell) (x y : C.R)
    (h : ∀ (D : Cell), IsLocalRing D.A → ∀ (p : C.Probe D), p.r x = p.r y) :
    x = y := by
  apply Module.eq_of_localization_maximal (R := C.R) (fun P _ => Localization.AtPrime P)
    (fun _ _ => Algebra.linearMap _ _)
  intro P hP
  let Q := Ideal.comap C.ρ P
  let A' := Localization.AtPrime Q
  let K' := Localization (Q.primeCompl.map C.ι)
  let ι' : A' →+* K' := IsLocalization.map _ C.ι
    (show Q.primeCompl ≤ (Q.primeCompl.map C.ι).comap C.ι from fun _ h => ⟨_, h, rfl⟩)
  let k := algebraMap C.K K'
  have square (x : C.A) : ι' (algebraMap C.A A' x) = k (C.ι x) :=
    IsLocalization.map_eq _ x
  let D : Cell := {
    A := A', K := K', R := Localization.AtPrime P
    t := algebraMap C.A A' C.t
    ι := ι'
    inj := IsLocalization.map_injective_of_injective _ _ _ C.inj
    u := Units.map k.toMonoidHom C.u
    invt := (square _).trans (congrArg k C.invt)
    ρ := localRingHom Q P C.ρ rfl
    red := by rw [localRingHom_to_map, C.red, map_zero] }
  let p : C.Probe D :=
    ⟨algebraMap C.A A', k, algebraMap C.R (Localization.AtPrime P), rfl,
     square, localRingHom_to_map Q P C.ρ rfl⟩
  exact h D (inferInstanceAs (IsLocalRing A')) p

end Cell

open Step

variable {n : ℕ} {E R R' : Type} [CommRing R] [CommRing R']
  (s : Step n E) (g : R →+* R')

lemma panel_map (x : s.Edge (0 : R)) :
    Units.map g.toMonoidHom (panel s x) = panel s (Edge.map g (map_zero _) x) := by
  apply Units.ext
  change g (panel s x).val = _
  rw [panel_val, panel_val, g.map_det]; rfl

lemma hub_map (e : E) (x : s.Edge (0 : R)) :
    Units.map g.toMonoidHom (hub s e x) = hub s e (Edge.map g (map_zero _) x) := by
  apply Units.ext
  change g (hub s e x).val = _
  rw [hub_val, hub_val, g.map_det]; rfl

lemma voice_map [Fintype E] (b : Bill E) (x : s.Edge (0 : R)) :
    Units.map g.toMonoidHom (b.voice s x) = b.voice s (Edge.map g (map_zero _) x) := by
  simp only [voice_apply, map_mul, map_prod, map_zpow, panel_map, hub_map]

lemma Cell.Probe.edge {C D : Cell} (p : C.Probe D) (x : s.Edge C.t) :
    Edge.map D.ρ D.red (Edge.map p.a p.tag x) =
      Edge.map p.r (map_zero _) (Edge.map C.ρ C.red x) := by
  apply Edge.ext
  all_goals
    funext e
    apply Units.ext
    ext i j
    exact p.special _

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
