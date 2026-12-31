module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Magazine
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab.Pod
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Offer

/-!
# Unary plate wind on a mandate year

With a fixed worthy head in view, if we have a stocked magazine at
the head's diadem and crown, run the wages on any of the indicated
axes. Obtain exactly wind and aim as needed in booster previews.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fort

open Wall Mandate Filter Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Author
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {P : Site l y}

/-- Fix head first. -/
abbrev battery (H : Head P)
    (money : Brocade (H.rise.shape H.rise.base))
    (cachet : money.Seal H.D.A.D) (lot : Set H.D.A.D.Stone) :
    Magazine H.rise := ⟨H.D, H.k, money, cachet, lot⟩

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}]
  {B : Backdrop} [QLinear B.N]
  {o : Foundry B S} {s : o.Shop}
  {m : Actual B p} {H₀ : Fleet B.rates p} {h : m.Warranty s l H₀}
  {I : Type} {U : UFrame I} {b : Album h.tape U}
  {D : Daylight S} {c : Census}

theorem gale (L : Fortified D c h) (eq : b.H = H₀)
    (a : Year b P) (H : Head P) (d : Bool)
    {r : KH.Ribbon m.outpost S} {A money cachet lot}
    (st : (battery H money cachet lot).Stocked D c P.t (P.side d) H.stamps r A)
    {sh : PIT.Shades a.cab.paid.lamp a.cab.bare.lamp}
    (placed : Positioned H.rise a.snap H.stamps (P.side d) (P.s.slot d) sh)
    (X : ℕ → H.D.Rig) (ray : ∀ i, ℚ →+ (H.counter d (X i)).Yaw)
    {J : UFrame ℕ} {ε : ℕ → ℚ}
    (nonneg : ∀ i, 0 ≤ ε i) (limit : Tendsto ε J.f (𝓝 0))
    (buy : ∀ i, ∃ n, (battery H money cachet lot).Prices n (X i) (ray i 1) ∧
      b.W ≤ (ε i : ℝ) * (n * H.D.A.depth))
    (t : Sleeve.Promoter a.cab.bare)
    (stn : t.s = a.cab.station (P.side d)) (pos : 0 < t.aperture) (lt : t.aperture < A)
    (tor : t.torches = ((narrow b (fun _ => r)).duo (P.side d) A a.m).cut) :
    (∃ wide, Sleeve.Wind t J A wide
      (fun i u => (a.cab.till H d (X i)).deposit.office.duo.cut (ray i u)) ε sh) ∧
    ∀ i, XP.AimsAt (P.side d) A (ray i) (H.counter d (X i)).ledger.heading := by
  let R : (battery H money cachet lot).Fire := ⟨J, ε, X, fun i => ray i 1⟩
  let w := (R.salvo t.aperture A).pawn a.snap H.stamps (P.side d) (P.s.slot d)
    (narrow b (fun _ => r)) sh
  have load : R.Loaded b.W := ⟨nonneg, limit, buy⟩
  have stocked : Stock w _ _ :=
    Magazine.Stocked.stock (x := a.snap) st load L eq placed pos lt
  have e : ray = w.ρ := by
    funext i
    apply AddMonoidHom.ext
    intro u
    exact ((congrArg (ray i) (smul_eq_mul u (1 : ℚ) |>.trans (mul_one u))).symm.trans
      (map_rat_smul (ray i) u 1))
  rw [e]
  refine ⟨⟨w.k, ?_, ?_⟩, stocked.aim⟩
  · rw [stn, tor]
    exact stocked.agrees
  · rw [stn]
    exact stocked.laminate

omit [Serre.Available] in
lemma positioned_side {a : Year b P} (cur : a.Current)
    (cover : a.d.Covers P.F) (ci : U.CI)
    {sh : PIT.Shades a.cab.paid.lamp a.cab.bare.lamp}
    (shade : ∀ᶠ i in U.f, (sh i).Sound)
    (H : Head P) (d : Bool) :
    Positioned H.rise a.snap H.stamps (P.side d) (P.s.slot d) sh := by
  obtain ⟨f,hf,_⟩ := cur.clear
  have sub : P.side d ⊆ P.F := by cases d; exact P.left; exact P.right
  exact
    { ci
      range := ⟨cur.w, hf.booked.high, hf.booked.deep⟩
      focus := ⟨_, hf.inFocus⟩
      covers := fun _ hx => sub.trans (cover _ hx)
      slots := by cases d; exact cur.good.left; exact cur.good.right
      venue := cur.good.quake (P.s.slot_mem d)
      ordinary := fun _ => cur.good.sane.ordinary
      shade }

end OAI.NumberTheory.Langlands.LatticeModifications.Fort
