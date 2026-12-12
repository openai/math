module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.WeightInterpolate
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Weighted
public import OAI.NumberTheory.Transcendence.Modularity.Galois.AbsIrr

/-!
# Weight two comparisons

Integral attachments in weight two give the same action up to basis change
as the weight-two compatibility theorem.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Pat.Weight Arith Arith.Local Filter
open Nat (Primes)

variable {p : Primes} {ρ : Res p} {r : GR GQ (OBar p)} {e : Entry}

lemma Entry.Attached.absIrr (hr : e.Attached ρ r) (hρ : ρ.Good) : r.AbsIrr := by
  rw [← GR.absIrr_map _ (IsLocalRing.residue _)]
  change r.reduceBar.AbsIrr
  rw [hr.reduce]
  exact hρ.absIrr.map _

variable [FrobeniusDensity] {D : Systems} {f : NF 0}

lemma Entry.Attached.candidate (hr : e.Attached ρ r) (g : GQ) :
    Candidate e g (r.tr g) := by
  apply inf_neBot_iff.mpr
  intro U hU S hS
  obtain ⟨q, ⟨z, hm⟩, hne, hg, h⟩ := ((frequently_FrobQ
    ((continuous_id.prodMk (GR.continuous_tr hr.continuous)).tendsto g hU)).and_eventually
    ((eventually_cofinite_ne p).and (e.f.good_cofinite.and (mem_samples.mp hS)))).exists
  exact ⟨_, hm, h _ _ ((congrArg (oToC p) (GR.tr_conj ..)).trans (hr.trace_frob hne hg))⟩

lemma Attached₂.change_attached (hD : Attached₂ p D)
    (hr : (two f).Attached ρ r) (hρ : ρ.Good) :
    ∃ s, (r.map (oToC p)).change s = D f :=
  ((hr.absIrr hρ).map (oToC p)).exists_change <|
    funext fun g => (GR.tr_map ..).trans ((hr.candidate g).agrees hD f)


end OAI.NumberTheory.Transcendence.Modularity
