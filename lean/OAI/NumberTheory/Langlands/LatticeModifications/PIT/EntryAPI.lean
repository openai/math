module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Login
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TellerRetake
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reckon
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shades.Family

/-!
# Entry criteria for paid prices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I D E ι κ : Type} {M : Machine I} {R : M.Revision}
    [AddCommGroup D] [AddCommGroup E]

structure Office.Regular (o : Office M D) (s : Station I) (h : Heading D ι) : Prop where
  rules {p} : Valuable s h p → o.Rules s p
  reckons : Reckons s o.lamp

structure Viewer.Unshaded (v : Viewer M) (s : Station I) (h : Heading D ι) : Prop where
  dark (i X) : (v.lamp i).τ.app X = 0
  factor (i) : (v.lamp i).factor = 1
  capped {p} : Valuable s h p →
    ∃ c : ℝ, ∀ᶠ i in s.U.f, len _ (v.obj p.box i) ≤ c

variable [Serre.Available.{0}]

abbrev Office.gate (o : Office M D) (s : Station I) (h : Heading D ι) : Gantry M D ι :=
  ⟨s,h,o.reader s.U,(o.lease s).pass false⟩

abbrev Viewer.gate (v : Viewer M) (s : Station I) (h : Heading D ι) : Gantry M D ι :=
  ⟨s,h,v.reader s.U, fun _ _ _ => True⟩

variable {s t : Station I} {h : Heading D ι} {k : Heading E κ}

namespace Gantry

/-- Entering a wide office from the bare viewer at zero yaw. -/
structure Dawn (s : Station I) (h : Heading D ι) (k : Heading E κ)
    (v : Viewer M) (o : Office M E) : Prop where
  clear : v.Unshaded s h
  reg : o.Regular s k
  mask : o.mask = v.mask
  shades : ∃ S : Shades o.lamp v.lamp, S.Sound s
  high (x) : s.F.White x → OrdLE s x ⊤ (o.duo.hi 0)
  low (x) : s.F.White x → OrdLE s x (o.duo.lo 0) (Plate.push ⊤ o.lamp.τ)

/-- Wide versus narrow, the cuts matched. -/
structure Noon (s : Station I) (h : Heading D ι) (k : Heading E κ)
    (n : Office M D) (o : Office M E) (φ : D →+ E) : Prop where
  old : n.Regular s h
  new : o.Regular s k
  mask : o.mask = n.mask
  shades : ∃ S : Shades o.lamp n.lamp, S.Sound s ∧
    ∀ w d, h.live w d → ∀ b, S.Matches s (o.duo.cut (φ d) b) (n.duo.cut d b)

/-- Same lamps across a revision. -/
structure Transit (s : Station I) (h : Heading D ι) (t : Station I) (k : Heading E κ)
    (o : Office M D) (d : Duplex (M := M.revise R) o.lamp E) (φ : D →+ E) : Prop where
  old : o.Regular s h
  new : (Office.mk (o.toViewer.revise R) d).Regular {t with U := s.U} k
  covers : s.TwinCover M R
  cut (w y) : h.live w y → ∀ b,
    (o.duo.cut y b).Alike (R := R) (d.cut (φ y) b) s w

structure Logins (M : Machine I) (s : Station I)
    (h : Heading D ι) (k : Heading E κ) : Prop where
  dawn {v o} : Dawn s h k v o →
    Nonempty (Login (R := M.R) (v.gate s h) (o.gate s k) 0)

  noon {n o φ} : Noon s h k n o φ →
    Nonempty (Login (R := M.R) (n.gate s h) (o.gate s k) φ)
  transit {R : M.Revision} {t o d φ} :
    Transit (R := R) s h t k o d φ →
    ∃ L : Login (R := R) (o.gate s h)
      ((Office.mk (o.toViewer.revise R) d).gate {t with U := s.U} k) φ,
      L.af = AF.id _

end Gantry

class LoginLaw : Prop where
  logins [Serre.Available.{0}] {I D E ι κ : Type}
      [AddCommGroup D] [AddCommGroup E]
      (M : Machine I) (s : Station I)
      (h : Heading D ι) (k : Heading E κ) :
    Gantry.Logins M s h k

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
