module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PlusSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PlusLocalSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PlusSymSpec
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Hermite
import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PlusRepatch
import OAI.NumberTheory.Transcendence.Groups.Structure.SSDiagonal

/-!
# Adelically repatching to meet the thresholds
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus

open Matrix Groups Arith.Local J Deep

variable {K E : IntermediateField ℚ ℂ} [NumberField K] [NumberField E]
  {n : Type} [DecidableEq n] [Fintype n]
  (X : Sys K n) (r : Report n) (D : Input X.componentField E r)

lemma enhance [Arith.Hermite] (aux : AuxSym) (transfer : Transfer)
    (ti : NumberField.IsTotallyComplex E)
    (agree : ∀ p σ, (X.base X.le_componentField).rhoAdic p σ = D.point p σ)
    (b : ℕ) (good : Widespread X b) : Enhanced X r b := by
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (r.b + 1)
  have tr := transfer r.cover r.b (D.image.mod_good ⟨q, hp⟩ hq).toGenericGood D.image.spread
  have : NumberField X.componentField := by
    let := (IntermediateField.inclusion D.le).toAlgebra
    exact NumberField.of_tower ℚ E _
  obtain ⟨L, N, _, _, le, kn, ln, u, pat⟩ := D.repatch tr aux
  have kl := X.le_componentField.trans le
  have agree' (p) (x) :
      r.cover.q (coords u p x) = X.rhoAdic p (Subgroup.inclusion (GK_antitone kl) x) :=
    (pat.lifts p x).trans (agree p _).symm
  have crystal (p : Nat.Primes) (hp : b < p.val) (ι : qbar →+* Qpbar p) :
      PeriodProperty r.cover.H (BC p) ((coords u p).comp (resK L ι)) := by
    refine (tr p).crystal (isOpen_localGal L ι) _
      (fun g => pat.coord_mem p (resK L ι g)) (pat.semistable p (tr p) ι) ?_
    exact period_restrict (good.crystalline p hp ι) (localGal_antitone ι kl)
      (fun g => agree' p (resK L ι g))
  have unram (p ℓ : Nat.Primes) (ne : p ≠ ℓ) (bound : b < ℓ.val)
      (ι : qbar →+* Qpbar ℓ) (x : GK L) (hx : x ∈ J.inertiaAt L ι) : coords u p x = 1 := by
    have kern : coords u p x ∈ r.cover.Z ℚ_[p] :=
      ⟨pat.coord_mem p x, (agree' p x).trans (good.unramified p ℓ ne bound ι _ hx)⟩
    exact IsUnip.eq_one_of_isSS (pat.unipotent p ℓ ne ι x hx)
      (IsSS.of_pow (Nat.cast_ne_zero.mpr D.good.iso.order_pos.ne')
        (congrArg Units.val (D.kernel_pow kern)))
  obtain ⟨full, large⟩ := D.full_of_onto pat.onto
  exact ⟨L, inferInstance, le, pat.totally_complex ti, u, pat.cont, pat.mem, agree',
    ⟨fun p ι => pat.semistable p (tr p) ι, ⟨b, crystal⟩, pat.unipotent, ⟨b, unram⟩⟩,
    full, large, crystal, unram⟩

public theorem Upgrade.assemblyStep [Arith.Hermite] (aux : AuxSym) (transfer : Transfer) :
    Upgrade := by
  intro geo lift K _ n _ _ X hx b good r hr
  obtain ⟨E, _, le, ti, s, ct, mem, eq, props, full⟩ := lift X hx r hr
  obtain ⟨ρ, agree, correct⟩ := hr
  have lift_eq x (p : Nat.Primes) :
      r.cover.q (coords s p x) =
        rationalize p (localRep ρ p (Subgroup.inclusion (GK_antitone le) x)) :=
    (eq p x).trans (agree p (Subgroup.inclusion (GK_antitone le) x))
  let D : Input X.componentField E r :=
    ⟨le, ρ, correct.exact_image, s, ct, mem, lift_eq, props, full⟩
  exact enhance X r D aux transfer ti agree b good

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Plus
