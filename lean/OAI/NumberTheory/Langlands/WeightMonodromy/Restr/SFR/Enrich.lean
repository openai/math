module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Enrichment.EnrichAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.WildResult
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request.RequestPhase
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Cast.CastLaw
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Cast.CastStep
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Descend
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.MasonPrice
import OAI.NumberTheory.Langlands.LField.Basic

/-!
Enrich a wild diagram.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {K : GField} (r : Request K K) {Ω : Type}
  {c c' rate : ℝ}

private abbrev native : r.V → Site r.coords K.G :=
  sites K r.primes r.coords K.G

private theorem regular (v : r.V) : (native r v).Regular where
  n_pos := v.val.toPlace.weight_pos
  long := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ v.val.p.val by
    exact_mod_cast v.val.p.prop.two_le)

private theorem full (unram : ∀ p ∈ r.primes, Unram K p)
    (price : Price c (Real.log r.anchor.val) c')
    (D : Result Ω r c rate) (wild : D.Wild) :
    (mason D.diagram r.world).Law r.world (native r) (NumberField.rootDiscr K) c' := by
  have ord (v : r.V) : v ∈ r.world.ordinary :=
    unram _ ((r.mem_places _).mp v.property)
  have cast (v : r.V) : Cast (D.diagram.loc v) r.world v (native r v) := by
    refine ⟨D.valid.basic v, D.valid.ordinary (ord v), rfl, ?_, rfl, ?_, regular r v⟩
    · simp only [Request.world, Request.addr, native, sites]
      split <;> rfl
    · simp only [Request.world, Request.place, GField.incl,
        LField.incl_refl, FinPlace.restrict_id, native, sites]
      ext; rfl
  refine ⟨D.valid, fun _ => rfl, regular r, fun v _ hx => (cast v).law hx, ?_, ?_, ?_⟩
  · intro v x y le hy
    exact (cast v).step le hy (r.place v).phaseData_valid
      (r.phase_e v (ord v)) (r.phase_L v) (wild v)
  · intro x hx a b ab ι _ v w J t hw _ _
    exact mason.translate D.valid rfl hx ab hw
  · intro x hx a hd t ht w hw J S M hj
    exact mason.bound price rfl (fun v => (regular r v).n_pos.le) D.bounded hx hd ht hw hj

public theorem enrichment (wild : WildRestrictionThm) : Enrichment := by
  obtain ⟨c, hc, make⟩ := wild
  intro pstar hp
  obtain ⟨c', price⟩ := Price.exists_price hc (Real.log pstar.val)
  refine ⟨c', price.large, ?_⟩
  intro K anc track addr unram Y _ _ _ trans Ω _ _ rate pos
  let r : Request K K := ⟨le_rfl, track, addr, pstar⟩
  obtain ⟨D, hd⟩ := make r ⟨hp,anc⟩ Ω rate pos
  have h := full r unram price D hd
  obtain ⟨a⟩ := ‹Nonempty Y›
  have m (v : r.V) : (native r v).Match (sites K track addr Y v) (fun g => g • a) :=
    ⟨rfl, rfl, rfl, fun g => mul_smul _ g a⟩
  exact ⟨D.C, D.D, _, _, _, _, D.diagram, D.panel, _, r.world,
    h.descend (Orbit.action trans a) m, D.rate_eq⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
