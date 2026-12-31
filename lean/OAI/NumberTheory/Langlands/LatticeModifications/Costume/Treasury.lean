module

public import OAI.NumberTheory.Langlands.LatticeModifications.Year

/-!
# The KH Treasury

Horizontal coupons. On positive words we work with projectors on
*ambient currency*, indexed even before a prepared record is chosen.
Pay with the image through the actual record quotient.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Costume
open Supply PIT
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}

/-- Currency soaking. Used only on plain words, and only in inventory. -/
structure Treasury (x : Costume E S) where
  soak (T : Tray) (y : ℚ) (A : Tokens) :
    Mor (x.wire (E.currency T A)) (x.wire (E.currency T A))

namespace Treasury

variable {x : Costume E S} (r : x.Treasury)

/-- Yearly award map. -/
def award (a : S.Record) (y : ℚ) (A : Tokens) :=
  r.soak a.tray y A ≫ₐ x.bill a A

/-- Post the ordinary currency rotor through the award map. -/
abbrev grant (a : S.Record) (y : ℚ) {A : Tokens} (v : Spigot (E.currency a.tray A)) :
    (x.gear a).Mover A :=
  (v.map x.wire.toSTFun).post (r.award a y A)

def mint (a : S.Record) (y : ℚ) : ButtonPass (x.gear a) :=
  fun A w => A.Plain ∧ ∃ v, v.Rotor E.rank ∧ r.grant a y v = w

/-- Coupon seen at a specific width. -/
def coupon (v : x.View) (a : S.Record) (y : ℚ) (A : Tokens) :
    Sb (((x.eye v).eval) ((x.gear a).v (deg A))) :=
  ((x.eye v).eval.map (r.award a y A)).range

structure Sound : Prop where
  free (T A) : r.soak T 0 A = aid _
  guard {T T' : Tray} :
    T'.Names → T ⊆ T' → ∀ A ⊆ T.kit.tokens, A.Plain → ∀ y,
    ArrowEq (r.soak T y A) (r.soak T' y A)

variable {r}

/-- Yaw zero: all costume sparks. -/
theorem mint_zero (hr : r.Sound) (a) : r.mint a 0 = x.mint a := by
  funext A v
  simp [mint, grant, award, hr.free, Costume.mint, Costume.issue]

theorem plentiful (r : x.Treasury) (e : E.On) (a y A) (h : A.Plain) : ∃ v, r.mint a y A v :=
  ⟨_, h, E.src _, e.rotor _, rfl⟩

theorem rank (h : x.Staffed) {a y A v} (hv : r.mint a y A v) : x.B.rank v.carrier = 1 := by
  obtain ⟨-,u,hu,rfl⟩ := hv
  exact (h.rank _).trans hu.rank

end Treasury
end OAI.NumberTheory.Langlands.LatticeModifications.Costume
