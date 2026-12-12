module

public import OAI.NumberTheory.Transcendence.Curves.Paths.GalRel
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
import OAI.NumberTheory.Transcendence.Geo.Betti.Turn
import OAI.NumberTheory.Transcendence.Schanuel.Kummer.Grading
import OAI.NumberTheory.Transcendence.Arith.Local.CycBridge
import OAI.NumberTheory.Transcendence.Shared.PadicMod

/-!
# Winding for Kummer paths

Logarithmic displacement along a path avoiding `-1` is computed from a
continuous logarithm of the translated path. On loops this gives integral
winding. The `2`-adic winding of a unit along profinite loops is continuous
and transforms under the cyclotomic character.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.IteratedPeriods.KummerPath

open Filter Topology
open scoped unitInterval

@[expose] public def AvoidsPole (p : C(I,ℂ)) : Prop :=
  ∀ t, 1 + p t ≠ 0

open Classical in
def translateToUnit (a : ℂ) : ℂˣ :=
  if h : 1 + a ≠ 0 then Units.mk0 _ h else 1

lemma coe_translateToUnit (a : ℂ) (h : 1 + a ≠ 0) :
    (translateToUnit a : ℂ) = 1 + a := by simp [translateToUnit, h]

variable {a b c : ℂ}

def translatePathToUnits (p : Path a b) (h : AvoidsPole p.toContinuousMap) :
    Path (translateToUnit a) (translateToUnit b) where
  toFun t := translateToUnit (p t)
  continuous_toFun := by
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    exact (continuous_const.add p.continuous).congr (fun t => (coe_translateToUnit _ (h t)).symm)
  source' := by rw [p.source]
  target' := by rw [p.target]

public def logDisplacement (p : C(I,ℂ)) : ℂ := by
  classical
  exact if h : AvoidsPole p then Betti.logDelta
    (translatePathToUnits (a := p 0) (b := p 1) ⟨p,rfl,rfl⟩ h) else 0

lemma logDisplacement_eq (p : Path a b) (h : AvoidsPole p.toContinuousMap) :
    logDisplacement p.toContinuousMap = Betti.logDelta (translatePathToUnits p h) := by
  obtain ⟨p,rfl,rfl⟩ := p
  unfold logDisplacement
  rw [dite_eq_left h]

public lemma AvoidsPole.trans {p : Path a b} {q : Path b c}
    (hp : AvoidsPole p.toContinuousMap) (hq : AvoidsPole q.toContinuousMap) :
    AvoidsPole (p.trans q).toContinuousMap := by
  intro t
  change 1 + (p.trans q) t ≠ 0
  rw [Path.trans_apply]; split
  · exact hp _
  · exact hq _

public lemma logDisplacement_trans {p : Path a b} {q : Path b c}
    (hp : AvoidsPole p.toContinuousMap) (hq : AvoidsPole q.toContinuousMap) :
    logDisplacement (p.trans q).toContinuousMap = logDisplacement p.toContinuousMap + logDisplacement q.toContinuousMap := by
  rw [logDisplacement_eq _ (hp.trans hq), logDisplacement_eq _ hp, logDisplacement_eq _ hq, ← Betti.logDelta_trans]
  congr 1
  apply Path.ext; funext t
  change translateToUnit ((p.trans q) t) = _
  rw [Path.trans_apply, Path.trans_apply]
  split <;> rfl

public lemma AvoidsPole.symm {p : Path a b} (hp : AvoidsPole p.toContinuousMap) :
    AvoidsPole p.symm.toContinuousMap := fun _ => hp _

public lemma logDisplacement_symm {p : Path a b} (hp : AvoidsPole p.toContinuousMap) :
    logDisplacement p.symm.toContinuousMap = -logDisplacement p.toContinuousMap := by
  rw [logDisplacement_eq _ hp.symm, logDisplacement_eq _ hp, ← Betti.logDelta_symm]
  rfl

lemma logDisplacement_of_logLift {p : C(I,ℂ)} (l : I → ℂ) (hc : Continuous l)
    (hl : ∀ t, Complex.exp (l t) = 1 + p t) :
    AvoidsPole p ∧ logDisplacement p = l 1 - l 0 := by
  have hp : AvoidsPole p := fun t => (hl t) ▸ Complex.exp_ne_zero _
  refine ⟨hp,?_⟩
  rw [logDisplacement, dite_eq_left hp]
  exact Betti.logDelta_eq _ l hc (fun t => (hl t).trans (coe_translateToUnit _ (hp t)).symm)

public lemma logDisplacement_zero : logDisplacement 0 = 0 :=
  (logDisplacement_of_logLift (p := 0) (fun _ => 0) continuous_const (by simp)).2.trans (sub_self _)

public lemma AvoidsPole.exists_logLift {p : C(I,ℂ)} (hp : AvoidsPole p) :
    ∃ l : I → ℂ, Continuous l ∧ (∀ t, Complex.exp (l t) = 1 + p t) ∧ logDisplacement p = l 1 - l 0 := by
  let q := translatePathToUnits (a := p 0) (b := p 1) ⟨p,rfl,rfl⟩ hp
  refine ⟨Betti.logAlong q, ContinuousMap.continuous _, fun t => ?_, ?_⟩
  · exact (congrArg Units.val (Betti.cexp_logAlong q t)).trans (coe_translateToUnit _ (hp t))
  · rw [logDisplacement, dite_eq_left hp]
    rfl

public lemma AvoidsPole.eventually_logDisplacement {p : C(I,ℂ)} (hp : AvoidsPole p) :
    ∀ᶠ q in 𝓝 p, AvoidsPole q ∧ logDisplacement q = logDisplacement p +
      (Complex.log ((1 + q 1) / (1 + p 1)) - Complex.log ((1 + q 0) / (1 + p 0))) := by
  obtain ⟨l,hc,e,val⟩ := hp.exists_logLift
  have hs : ∀ᶠ q in 𝓝 p, ∀ t ∈ Set.univ, (1 + q t) / (1 + p t) ∈ Complex.slitPlane := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
    have ca : ContinuousAt (fun r : C(I,ℂ) × I => (1 + r.1 r.2) / (1 + p r.2)) (p,t) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (hp t)
    exact ca.eventually (Complex.isOpen_slitPlane.eventually_mem (by simp [hp t]))
  filter_upwards [hs] with q h
  have r := logDisplacement_of_logLift (p := q) (fun t => l t + Complex.log ((1 + q t) / (1 + p t)))
    (hc.add (((continuous_const.add q.continuous).div
      (continuous_const.add p.continuous) hp).clog (fun t => h t trivial))) (fun t => by
        rw [Complex.exp_add, e, Complex.exp_log (Complex.slitPlane_ne_zero (h t trivial)),
          mul_div_cancel₀ _ (hp t)])
  refine ⟨r.1,?_⟩
  rw [val, r.2]
  abel

public lemma continuousAt_logDisplacement {p : C(I,ℂ)} (hp : AvoidsPole p) :
    ContinuousAt logDisplacement p := by
  have l (t) : ContinuousAt (fun q : C(I,ℂ) => Complex.log ((1 + q t) / (1 + p t))) p :=
    (ContinuousAt.div_const (continuousAt_const.add (continuous_eval_const t).continuousAt) _).clog
      (by simp [hp t])
  exact (continuousAt_const.add ((l 1).sub (l 0))).congr
    (hp.eventually_logDisplacement.mono fun _ h => h.2.symm)

public def winding (p : Path a a) : ℤ := by
  classical
  exact if h : AvoidsPole p.toContinuousMap then Betti.wind (translatePathToUnits p h) else 0

public lemma logDisplacement_div_tatePeriod_eq_winding {p : Path a a} (hp : AvoidsPole p.toContinuousMap) :
    logDisplacement p.toContinuousMap / tatePeriod = winding p := by
  rw [winding, dite_eq_left hp, logDisplacement_eq _ hp, div_eq_iff tatePeriod_ne_zero]
  exact Betti.logDelta_wind _

public lemma winding_trans {p q : Path a a} (hp : AvoidsPole p.toContinuousMap)
    (hq : AvoidsPole q.toContinuousMap) :
    winding (p.trans q) = winding p + winding q := by
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_add, ← logDisplacement_div_tatePeriod_eq_winding hp, ← logDisplacement_div_tatePeriod_eq_winding hq, ← logDisplacement_div_tatePeriod_eq_winding (hp.trans hq),
    logDisplacement_trans hp hq, add_div]

public lemma eventually_eq_winding {p : Path a a} (hp : AvoidsPole p.toContinuousMap) :
    ∀ᶠ q in 𝓝 p, winding q = winding p := by
  have t : ContinuousAt (fun q : Path a a => q.toContinuousMap) p :=
    continuous_induced_dom.continuousAt
  filter_upwards [t.eventually hp.eventually_logDisplacement] with q h
  apply Int.cast_injective (α := ℂ)
  rw [← logDisplacement_div_tatePeriod_eq_winding h.1, ← logDisplacement_div_tatePeriod_eq_winding hp, h.2]
  simp

public lemma exists_winding (n : ℤ) :
    ∃ p : Path (0:ℂ) 0, AvoidsPole p.toContinuousMap ∧ winding p = n := by
  let l (t : I) := t.val * ((n:ℂ) * tatePeriod)
  let p : Path (0:ℂ) 0 := {
    toFun t := Complex.exp (l t) - 1
    continuous_toFun := by unfold l; fun_prop
    source' := by simp [l]
    target' := by simp [l, tatePeriod, Complex.exp_int_mul_two_pi_mul_I]
  }
  obtain ⟨h,d⟩ := logDisplacement_of_logLift (p := p.toContinuousMap) l (by unfold l; fun_prop)
    (fun _ => (add_sub_cancel ..).symm)
  refine ⟨p,h,Int.cast_injective (α := ℂ) ?_⟩
  rw [← logDisplacement_div_tatePeriod_eq_winding h, d]
  simp [l, tatePeriod_ne_zero]

open Curves Schanuel.Kummer

section

variable {A : Type} [CommRing A] [Algebra ℚ A]
  {x : Sol (algebraMap ℚ ℂ) A} {t : A} (u : IsUnit t)

lemma eq_of_turns (p : ProPath x x) (w w') (h : Turns t p 0 w)
    (h' : Turns t p 0 w') : w' = w := by
  simpa using h.galois h' (.one p)

include u

lemma isClosed_turns : IsClosed {z : ProPath x x × ℤ_[2] | Turns t z.1 0 z.2} := by
  apply isClosed_of_closure_subset
  intro z hz
  refine ⟨u, by rw [div_self (u.map x).ne_zero, Complex.exp_zero], ?_⟩
  intro n B r hr v
  have hc : Continuous (code n 0) := by
    exact continuous_const.mul ((continuous_of_discreteTopology
      (f := fun a => (tateChar (2^n) a : ℂ))).comp (PadicInt.continuous_toZModPow n))
  have left : Continuous (fun p => B.tr p v r) :=
    ((B.lc x x v).comp (fun w => w r)).continuous
  exact (isClosed_eq (left.comp continuous_fst) (continuous_const.mul (hc.comp continuous_snd))).closure_subset_iff.mpr
    (fun _ h => h.move n B r hr v) hz

lemma turns_winding (p : Path x x) (q : Path a a)
    (eq : ∀ i, p i t = 1 + q i) :
    Turns t (.of (.mk p)) 0 (winding q) := by
  have avoid : AvoidsPole q.toContinuousMap := fun i => eq i ▸ (u.map (p i)).ne_zero
  obtain ⟨l,hc,e,val⟩ := avoid.exists_logLift
  apply Turns.transfer
  have d : 0 + tatePeriod * winding q = l 1 - l 0 := by
    rw [zero_add, mul_comm, ← val, ← (div_eq_iff tatePeriod_ne_zero).mp (logDisplacement_div_tatePeriod_eq_winding avoid)]
  rw [show 2 * (Real.pi:ℂ) * Complex.I = tatePeriod from rfl, d]
  apply Turns.of_log u _ _ hc
  intro i
  have el j : Complex.exp (l j) = p j t := (e j).trans (eq j).symm
  rw [Complex.exp_sub, el, el, p.source]

lemma exists_turns (p : ProPath x x) : ∃ w, Turns t p 0 w := by
  induction p using ProPath.induction with
  | closed =>
    convert isClosedMap_fst_of_compactSpace _ (isClosed_turns (x := x) u)
    ext
    simp
  | of p =>
    induction p using Quotient.inductionOn with
    | _ p =>
      exact ⟨_, turns_winding u p (p.map ((Sol.continuous_apply t).sub continuous_const))
        (fun i => (add_sub_cancel ..).symm)⟩

def rationalPadicWinding (p : ProPath x x) : ℤ_[2] := (exists_turns u p).choose

lemma turns_iff_rationalPadicWinding_eq (p : ProPath x x) (w) : Turns t p 0 w ↔ rationalPadicWinding u p = w := by
  have h : Turns t p 0 (rationalPadicWinding u p) := (exists_turns u p).choose_spec
  exact ⟨fun hw => eq_of_turns _ _ _ hw h, fun e => e ▸ h⟩

lemma continuous_rationalPadicWinding : Continuous (rationalPadicWinding (x := x) u) := by
  refine continuous_iff_isClosed.mpr fun S h => ?_
  convert isClosedMap_fst_of_compactSpace _
    ((isClosed_turns (x := x) u).inter (h.preimage continuous_snd))
  ext
  simp [turns_iff_rationalPadicWinding_eq u]

end

open Arith.Local

lemma character_eq_cyclotomicCharacter (g : Gal(ℂ/ℚ)) :
    χ g = cyclotomicCharacter ℂ 2 g.toRingEquiv := by
  have h : cycQ 2 (galRes g) = cyclotomicCharacter ℂ 2 g.toRingEquiv :=
    cyclotomicCharacter_eq 2 (algebraMap qbar ℂ) (galRes g).toRingEquiv _ (coe_galRes g)
  rw [← h]
  exact Units.ext (proj_cycHat two _)

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Algebra ℚ A]
  {ι ι' : K →+* ℂ} {x : Sol ι A} {x' : Sol ι' A} {t : A} (u : IsUnit t)

def restrictScalarsQ : C(Sol ι A, Sol (algebraMap ℚ ℂ) A) where
  toFun x := ⟨x.toRingHom, fun r => DFunLike.congr_fun (Subsingleton.elim
    (x.toRingHom.comp (algebraMap ℚ A)) (algebraMap ℚ ℂ)) r⟩
  continuous_toFun := (Sol.continuous_iff _).mpr (fun a => Sol.continuous_apply a)

/-- The `2`-adic winding of a unit on profinite loops. -/
public def padicWinding (p : ProPath x x) : ℤ_[2] := rationalPadicWinding u (p.map restrictScalarsQ)

public lemma continuous_padicWinding : Continuous (padicWinding (x := x) u) :=
  (continuous_rationalPadicWinding u).comp (ProPath.continuous_map _)

public lemma padicWinding_of (p : Path x x) (q : Path a a)
    (eq : ∀ i, p i t = 1 + q i) :
    padicWinding u (.of (.mk p)) = winding q := by
  unfold padicWinding
  rw [ProPath.map_of, ← turns_iff_rationalPadicWinding_eq]
  exact turns_winding u (p.map restrictScalarsQ.continuous) q eq

public lemma padicWinding_gal {g : Gal(ℂ/ℚ)} {p : ProPath x x} {q : ProPath x' x'} (h : p.GalRel g q) :
    padicWinding u q = (cyclotomicCharacter ℂ 2 g.toRingEquiv).val * padicWinding u p := by
  have h' : (p.map restrictScalarsQ).GalRel g (q.map restrictScalarsQ) :=
    h.map (RingHom.id A) (fun _ _ => rfl) (fun _ _ => rfl)
  simpa [character_eq_cyclotomicCharacter, padicWinding] using
    ((turns_iff_rationalPadicWinding_eq u _ _).mpr rfl).galois ((turns_iff_rationalPadicWinding_eq u _ _).mpr rfl) h'

end OAI.NumberTheory.Transcendence.IteratedPeriods.KummerPath
