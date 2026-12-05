module

public import OAI.Yamabe.Index.TrilinearSymbol
public import OAI.Yamabe.Dirac.SymbolClutching
public import OAI.Yamabe.Index.RoundSymbol
public import OAI.Yamabe.Gauge.DiracRepresentation
import OAI.Yamabe.Index.ChiralCharacter
import OAI.Yamabe.Index.TwistedCharacter

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Index

open Character

open Monopole Dirac
open scoped NormedInstances Quaternion
local notation "tr" => LinearMap.trace ℝ _

private lemma together_clutch (k : K) (u : Sp1) : together k
    (clutch u) = Clutching.combinedClutch k u := by
  simp only [together, lift, ev_clutch, neg_neg, zpow_one]
  rfl

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma Character.ModelCharacter.ofShows {k : K} {r : SymbolData E F} [FiniteDimensional ℝ F] {χ : U → ℝ}
    (h : HasTargetCharacter k r χ) : ModelCharacter (r.symbolModel k) χ :=
  h.pattern _ _ (together_clutch k)

private lemma matterShows (k : K) : HasTargetCharacter k spinorCliffordPair (χM k) where
  src u x := by
    rw [spinorCliffordPair_ρ, SpinGaugeGroup.pos_spin, map_one]
    rfl
  trace := matterTrace k

private lemma matter (k : K) : ModelCharacter (spinorCliffordPair.symbolModel k) (χM k) :=
    .ofShows (matterShows k)

private lemma tri (k : K) : ModelCharacter (trilinearSymbol.symbolModel k) (χT k) := by
  refine .ofShows ⟨fun u x => ?_, fun g => ?_⟩
  · apply TrilinearSummand.incl_injective
    rw [trilinearSymbol_ρ, (matterShows k).src]
  · let c := trilinearSymbol.τ (together k g)
    let l := TrilinearSummand.incl.toLinearMap
    let h := c.toLinearMap ∘ₗ TrilinearSummand.pr.toLinearMap
    have eq : c.toLinearMap = h ∘ₗ l := LinearMap.ext fun x => by
      change c x = c (TrilinearSummand.pr (TrilinearSummand.incl x))
      rw [TrilinearSummand.pr_incl]
    have eq' : l ∘ₗ h =
        Spinor.tri.toLinearMap * (SpinGaugeGroup.neg (together k g)).toLinearMap :=
      LinearMap.ext fun x => by
        change TrilinearSummand.incl (trilinearSymbol.τ (together k g) (TrilinearSummand.pr x)) =
          Spinor.tri (spinorCliffordPair.τ (together k g) x)
        rw [← trilinearSymbol_τ_pr, TrilinearSummand.incl_pr]
    change tr c.toLinearMap = _
    rw [eq, LinearMap.trace_comp_comm', eq', triTrace]

private lemma scalar : ModelCharacter (scalarSymbol.symbolModel 0) χS := by
  apply ModelCharacter.ofShows
  unfold scalarSymbol
  apply hasTargetCharacter_block _ _ _ _ _ _ (fun _ => rfl)
  intro g
  change χS g * tr (LinearMap.id : Module.End ℝ ℝ) = χS g
  rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one, mul_one]

private lemma asdShows (k : K) : HasTargetCharacter k Gauge.asdSymbol.flip (χD k) := by
  unfold Gauge.asdSymbol
  apply hasTargetCharacter_block
  · intro u
    exact SpinGaugeGroup.adGauge_spin _
  intro g
  rw [tr_GA k g]
  · rfl
  · intro x i
    change GaugeAlgebra.pr i (SpinGaugeGroup.adGauge _ x) = _
    rw [together, SpinGaugeGroup.adGauge_proj, GaugeGroup.ad_proj, CoveringGaugeGroup.pr_ad]
    rfl
  · intro x
    exact SpinGaugeGroup.last_adGauge _ _

private lemma asd (k : K) : ModelCharacter (Gauge.asdSymbol.flip.symbolModel k) (χD k) :=
  .ofShows (asdShows k)

public theorem triPerm (k : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)) :
    (trilinearSymbol.symbolModel k).Test (trilinearSymbol.symbolModel (k ∘ σ)) :=
  (tri k).test (tri _) (perm k σ)

public theorem triAnchor :
    let s := scalarSymbol.symbolModel 0
    (trilinearSymbol.symbolModel ![-1,0,0]).Test ((s.prod s).prod (s.prod s)) :=
  (tri _).test scalar.dbl.dbl anchor

public theorem matterExchange (k : Fin 3 → ℤ) :
    let m := spinorCliffordPair.symbolModel k
    let x := trilinearSymbol.symbolModel ![k 0,0,0]
    let y := trilinearSymbol.symbolModel ![k 0,k 1,k 1]
    let z := trilinearSymbol.symbolModel k
    ((m.prod m).prod x).Test (((y.prod y).prod (y.prod y)).prod (z.prod z)) :=
  ((matter k).dbl.prod (tri _)).test ((tri _).dbl.dbl.prod (tri k).dbl) (exchangeM k)

public theorem asdExchange (k : Fin 3 → ℤ) :
    let s := scalarSymbol.symbolModel 0
    let z := fun i => trilinearSymbol.symbolModel ![-1,k i,k i]
    ((Gauge.asdSymbol.flip.symbolModel k).prod (s.prod s)).Test (((z 0).prod (z 1)).prod (z 2)) :=
  ((asd k).prod scalar.dbl).test (((tri _).prod (tri _)).prod (tri _)) (exchangeD k)

public theorem diagonal :
    ∃ (a : Spinor ≃L[ℝ] AntiSelfDual.Target GaugeAlgebra) (b : Spinor ≃L[ℝ] AntiSelfDual.Source GaugeAlgebra),
      (∀ v x, Gauge.asdSymbol.flip.σ v (a x) = b (spinorCliffordPair.σ v x)) ∧
      (∀ t x, Gauge.asdSymbol.flip.ρ (SpinGaugeGroup.split t) (a x) = a (spinorCliffordPair.ρ (SpinGaugeGroup.split t) x)) ∧
      (∀ t x, Gauge.asdSymbol.flip.τ (SpinGaugeGroup.split t) (b x) = b (spinorCliffordPair.τ (SpinGaugeGroup.split t) x)) := by
  let k : K := fun _ => -1
  let w : SO4 → U := fun t => (fun _ => (Spin4.pick t).1, (Spin4.pick t).2)
  have hw (t) : together k (w t) = SpinGaugeGroup.split t := by
    conv_rhs => rw [← Spin4.rot_pick t, SpinGaugeGroup.split_rot]
    simp [together, lift, k, ev, w]
  exact ((matterShows k).pattern w SpinGaugeGroup.split hw).matching
    ((asdShows k).pattern w SpinGaugeGroup.split hw) (diagTrace k (fun _ => rfl))

end Yamabe.Index

end OAI
