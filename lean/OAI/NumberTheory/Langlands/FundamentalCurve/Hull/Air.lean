module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Budgeted
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Transfer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Flight

/-!
# Assembly of flights
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open Spindle Entangle Reactor ED
open scoped Ac

section

variable {C : Ac.{0}} [Abel C]
variable {X Z : C} {b : Incidence (Sb Z)} {f : Flights (Sb (bip X Z))}

private lemma lengthColumn (ℓ : Length C ℝ) (c : Col) (Y : C) :
    ℓ (c.eval Y) = Fintype.card c.pos * ℓ Y := by
  induction c with
  | zero =>
    change ℓ 0 = Fintype.card Empty * ℓ Y
    simp
  | one =>
    change ℓ Y = Fintype.card Unit * ℓ Y
    simp
  | plus c d ih jh =>
    change ℓ (bip (c.eval Y) (d.eval Y)) = Fintype.card (c.pos ⊕ d.pos) * ℓ Y
    simp [ih, jh, add_mul]

lemma Soars.gcost (h : Soars b f) (ℓ : Length C ℝ) (j) :
    ℓ.sb (f.G j) = ℓ.sb (b.P j) := by
  have a := ℓ.modular (f.G j) (Sb.prod ⊤ ⊥)
  rw [h.meetG, h.joinG] at a
  simp only [Length.sb_prod, Length.sb_bot] at a
  linarith

lemma Soars.hcost (h : Soars b f) (ℓ : Length C ℝ) (k) :
    ℓ.sb (f.H k) = ℓ X + ℓ.sb (b.J k) := by
  have a := ℓ.modular (f.H k) (Sb.prod ⊥ ⊤)
  rw [h.meetH, h.joinH] at a
  simp only [Length.sb_prod, Length.sb_bot, Length.sb_top, Length.bip] at a
  linarith

lemma westPush (u : Sb X) :
    (bip.inl.push u : Sb (bip X Z)) = Sb.prod u ⊥ := by
  rw [join_prod, Mor.push_bot, sup_bot_eq]

lemma eastPush (v : Sb Z) :
    (bip.inr.push v : Sb (bip X Z)) = Sb.prod ⊥ v := by
  rw [join_prod, Mor.push_bot, bot_sup_eq]

lemma Soars.launch [Measured C] [LengthComplete C] (h : Soars b f) :
    Launch bip.inr.push (bip.inl.push ⊤) b f := by
  constructor
  · intro j
    rw [← join_prod, ← h.joinG]
    exact le_sup_left
  · intro j
    rw [eastPush, Sb.rk_eq, Sb.rk_eq, h.gcost, Length.sb_prod, Length.sb_bot, zero_add]
  · intro k
    rw [← join_prod]
    exact inf_eq_left.mp (h.under k)
  · intro k
    rw [eastPush, westPush, Sb.rk_eq, Sb.rk_eq, Sb.rk_eq, h.hcost]
    simp
  · intro k
    rw [eastPush, eastPush]
    exact h.meetH k
  · exact fun _ ↦ h.inter _ _
  · intro j k e
    rw [eastPush, eastPush]
    exact h.crossing _ _ e

end

variable {Λ : Type}
variable {G D : Ac.{0}} [Abel G] [Abel D]
variable {X : Λ → G} {Y : D} {x z : Col}
variable {s : ∀ l, K0 →+* Mor (X l) (X l)} {t : K0 →+* Mor Y Y}
variable {f : Assembly X Y}

def skyFlights (f : Assembly X Y) {c : Col}
    (a : ∀ l, Flights (Sb (c.eval (X l)))) : Flights (Sb (c.eval Y)) where
  G j := f c fun l ↦ (a l).G j
  H k := f c fun l ↦ (a l).H k

lemma Foil.soars (hf : Foil s t f)
    (b : ∀ l, Incidence (Sb (z.eval (X l))))
    (a : ∀ l, Flights (Sb ((x.plus z).eval (X l))))
    (ha : ∀ l, Soars (X := x.eval (X l)) (b l) (a l)) :
    Soars (X := x.eval Y) (Incidence.lim (f z) b) (skyFlights (c := x.plus z) f a) := by
  constructor <;> simp only [skyFlights, Incidence.lim]
  · intro j
    rw [← hf.top x, ← hf.bot z, ← hf.bot (x.plus z), ← hf.pair, ← hf.inf]
    exact congrArg (f (x.plus z)) (funext fun l ↦ (ha l).meetG j)
  · intro j
    rw [← hf.top x, ← hf.bot z, ← hf.pair, ← hf.pair, ← hf.sup]
    exact congrArg (f (x.plus z)) (funext fun l ↦ (ha l).joinG j)
  · intro k
    rw [← hf.top x, ← hf.pair, ← hf.inf]
    exact congrArg (f (x.plus z)) (funext fun l ↦ (ha l).under k)
  · intro k
    rw [← hf.bot x, ← hf.top z, ← hf.pair, ← hf.pair, ← hf.inf]
    exact congrArg (f (x.plus z)) (funext fun l ↦ (ha l).meetH k)
  · intro k
    rw [← hf.bot x, ← hf.top z, ← hf.top (x.plus z), ← hf.pair, ← hf.sup]
    exact congrArg (f (x.plus z)) (funext fun l ↦ (ha l).joinH k)
  · intro j k
    rw [← hf.bot (x.plus z), ← hf.inf]
    exact congrArg (f (x.plus z)) (funext fun l ↦ (ha l).inter j k)
  · intro j k e
    rw [← hf.bot x, ← hf.top z, ← hf.pair, ← hf.pair, ← hf.sup, ← hf.inf]
    exact congrArg (f (x.plus z)) (funext fun l ↦ (ha l).crossing j k e)

variable [Measured D] [LengthComplete D]

/-- Flight conditions primed on columns `x` and `z`. -/
def Airworthy (q : Charts Y) (x z : Col) (b : Incidence (Sb (z.eval Y))) : Prop :=
  let c := q (x.plus z)
  ∃ a : Flights (Sb ((x.plus z).eval Y)),
    Soars (X := x.eval Y) b a ∧
    (∀ j, c.reg (a.G j) ∧ c.deg (a.G j) = 0) ∧
    (∀ k, c.reg (a.H k) ∧ c.deg (a.H k) = 0)

lemma Foil.airworthy (hf : Foil s t f) {q : Charts Y}
    (hq : Budgeted f q) {r : Col}
    (w : ∀ l, Station (r.eval (X l))) {m n : Bool → ℕ}
    (pre : ∀ l, LocalPre (X l) m n (x.eval (X l)) (w l).P (w l).J (w l).h) :
    Airworthy q x (r.plus r)
      (Incidence.lim (f (r.plus r)) fun l ↦ (w l).furnace) := by
  choose a ha using fun l ↦ (w l).soars (pre l).fans
  refine ⟨_, hf.soars (x := x) (z := r.plus r) _ a ha, ?_, ?_⟩
  · intro j
    apply hq _ _ (m j)
    intro l ℓ
    rw [(ha l).gcost]
    simp [Station.furnace, (pre l).weightP j ℓ]
  · intro k
    apply hq _ _ (Fintype.card x.pos + n k)
    intro l ℓ
    rw [(ha l).hcost, lengthColumn]
    simp [Station.furnace, (pre l).weightJ k ℓ, add_mul]

variable [Measured G] [LengthComplete G]
open MeasureTheory

lemma Grand.Shows.armed
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {pay : Ω → Pay}
    {U : UFrame Λ} {β : ℝ} {cost : Bool → ℝ}
    {k : Grand X Y} (h : k.Shows U β cost) (ci : U.CI) {σ : Bool}
    (mass : μ.real Set.univ = Fintype.card x.pos)
    (b : ∀ l, Incidence (Sb (z.eval (X l))))
    (air : ∀ l, Airworthy (k.pre l) x z (b l))
    (land : Landed σ μ pay (k.post z) (Incidence.lim (k.land z) b)) :
    Armed β σ μ pay (Fintype.card x.pos * cost σ) := by
  obtain ⟨_, _, _, _, e, bp, q, wit, arrives⟩ := h x z σ
  rw [← mass] at bp ⊢
  refine ⟨Λ, U, ci, _, _, _, e, bp, _, q, wit, b, ?_, ?_⟩
  · choose a soar g h using air
    refine ⟨a, fun l ↦ (soar l).launch, fun l j ↦ (g l j).1, fun l k ↦ (h l k).1, ?_, ?_⟩
    · intro j T
      change Filter.Tendsto (fun l ↦ 1 * (k.pre l _).d T ((a l).G j)) _ _
      simp [Chart.d, fun l ↦ (g l j).2]
    · intro i T
      change Filter.Tendsto (fun l ↦ 1 * (k.pre l _).d T ((a l).H i)) _ _
      simp [Chart.d, fun l ↦ (h l i).2]
  · rw [funext arrives]
    exact land

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
