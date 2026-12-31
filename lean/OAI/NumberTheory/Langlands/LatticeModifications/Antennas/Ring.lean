module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Powered
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Wing.WingSignal

/-! # Hearing a wing contact after stamp kicks -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Emission PIT Probe Supply

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
variable {F : Face} {m : S.Records} {n : T.Records}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
variable {α : house x U F m ⟶ house y V F n} {H : Heart}

variable (x U F m) in
/-- Net roll at another stamp (no via). -/
abbrev off (l : Dial x U F m d s) (t : Stamp (x.machine m)) :=
  ((Abacus.mk t l.ruler).roll (bill x U F m)).pre (row x U F m)

variable {a : Pole x U F m d s H} {b : Pole y V F n d s H}

variable {G : Graph} {u : G.Map (net x U F m)}
variable {r : Signal G (net y V F n)}
variable {R : Roll (net x U F m) (Line ℚ d) H.C}
variable {S' : Roll (net y V F n) (Line ℚ d) H.C}

section

variable (u)
variable (k : Reel a.log R) (l : Reel b.log S')
variable (kp : ∀ v, k.ok (u.obj v)) (lp : ∀ v, l.ok (r.v v))
variable (z : r.Yoke (R.pre u) S')

/-- The conjugated contact. Iso is literally
`kickLeft ≪≫ yoke ≪≫ kickRight.symm`. -/
abbrev ringContact : Contact a.log b.log :=
  Contact.yoke u (Graph.Map.id _) ((k.pre u).yoke l kp lp z)

theorem ring_audible [PricingAPI] [PrismLaw]
    (e : Sunny s) (hx : Powered x U F m) (hy : Powered y V F n)
    (pa : a.Lit) (pb : b.Lit) (h : Reach α)
    (res : (pos x U F m).Resolves u) (full : r.Full)
    (c : r.Carry (((pos x U F m).pre u).post α.h) (pos y V F n)) :
    Audible α (ringContact u k l kp lp z) :=
  audible_yoke e hx hy pa pb h res full _ c

end

theorem Crosses.ring [PricingAPI] [PrismLaw]
    {W : Wing (net x U F m) (net y V F n)} (w : Crosses α W)
    (e : Sunny s) (hx : Powered x U F m) (hy : Powered y V F n)
    (pa : a.Lit) (pb : b.Lit) (h : Reach α)
    (z : W.signal.Yoke (R.pre W.left) S')
    (k : Reel a.log R) (l : Reel b.log S')
    (kp : ∀ v, k.ok (W.left.obj v)) (lp : ∀ v, l.ok (W.right v)) :
    Audible α (ringContact W.left k l kp lp z) :=
  ring_audible _ _ _ _ _ _ e hx hy pa pb h w.fixture.resolves W.full w.carries.some.carry

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
