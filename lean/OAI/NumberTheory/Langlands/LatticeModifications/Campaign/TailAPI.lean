module

public import OAI.NumberTheory.Langlands.LatticeModifications.NimbusLift
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Statute
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Tail

/-!
# Auction price

The geometry sells enough to get the rank estimate. Even if openness
is known only in an enlarged plaque algebra, we can get sales of
dispatches in the original one.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign
open Wall AG PressureRoots Sampling

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B]
  {Q : Shape (l.roster B)} {C : Scene Q l.field}

attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

variable {patch : Plaques (l.roster B).JAll (l.setting B).D}

/-- Weak sale: instead of meeting a finite patrol target,
directly deliver dispatch clearance to any port with canvases. -/
structure DispatchSale (T : Booth patch C.Strings) (ω : ℝ) : Prop where
  ball : T.ball = C.ball
  sells {E : Type} (p : Port patch C.Strings E) {area ok good} :
    p.booth = T → p.depth = VG l.field.K →
    (∀ b, ok b → p.honest b) →
    (∀ c, Canvas p.booth p.bounded priceIndex area ok good c) →
    p.Sells area Q.dim ω

namespace Statute

/-- Dispatch price for one tail estimate (first sticker shaved arbitrarily little). -/
def Ask {O : Layer Q} {M : Farm O} (s : Statute M C patch)
    (L : EPicR M.special.gd) (d e : VDivR M.param) (budget : ℝ) : Prop :=
  ∀ ⦃f⦄, s.pass L f → ∀ m ε, 0 < m → 0 < ε →
    ∃ T, DispatchSale (C := C) (patch := patch) T (budget + ε) ∧
      f.Flashes T (shave (s.post d) m) (s.post e) 1

def Auction {A : Ordnance Q} (X : A.Rig) (s : Statute X.farm C patch) : Prop :=
  ∀ (w : A.D.Cloud) L d e, OpenWall (X.upstairs w) (d - e) (L - X.farm.cl d) →
    s.Ask L d e (s.charge d e (L - X.farm.cl d))

end Statute
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
