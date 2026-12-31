module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Enrichment.EnrichAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.FlagsAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.AvAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Trim
import OAI.NumberTheory.Langlands.FinPlace.AlmostUnram

/-!
Assemble and trim.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

open Filter

variable {K : GField} {t : Finset Nat.Primes}

private theorem mem_places {v} : v ∈ places K t ↔ v.p ∈ t := by
  simp [places]

private theorem enlarge (hu : ∀ p ∈ t, Unram K p) :
    ∃ t' : Finset Nat.Primes, t ⊆ t' ∧ (∀ p ∈ t', Unram K p) ∧ Nontrivial ↥(places K t') := by
  have all : ∀ᶠ p in cofinite, Unram K p :=
    FinPlace.ratEquiv.symm.injective.tendsto_cofinite.eventually
      (FinPlace.almost_every_unram (algebraMap ℚ K))
  obtain ⟨p,hp⟩ := all.exists
  obtain ⟨q,hq,ne⟩ := (all.and (eventually_cofinite_ne p)).exists
  refine ⟨insert p (insert q t), ?_, ?_, ?_⟩
  · exact (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  · simpa using And.intro hp (And.intro hq hu)
  · obtain ⟨v, hv⟩ := FinPlace.p_surjective (K := K) p
    obtain ⟨w, hw⟩ := FinPlace.p_surjective (K := K) q
    refine ⟨⟨⟨v, mem_places.mpr (by simp [hv])⟩, ⟨w, mem_places.mpr (by simp [hw])⟩, ?_⟩⟩
    exact fun eq => ne (hw.symm.trans ((congrArg (fun z => z.val.p) eq.symm).trans hv))

public theorem combine (enrich : Enrichment) (average : Averaging)
    (reconstruct : Reconstruction) (flags : FlagsAPI) :
    SimultaneousFrobeniusRestrictions := by
  intro pstar hp
  obtain ⟨c,hc,make⟩ := enrich pstar hp
  refine ⟨c,hc,?_⟩
  intro K anc t addr hu Y _ _ _ trans Ω _ _ r n hr
  obtain ⟨t',le,hu',nt⟩ := enlarge hu
  have l : 0 < Real.log r := Real.log_pos (by exact_mod_cast hr)
  obtain ⟨_,_,_,_,_,_,_,P,F,_,layer,pr⟩ :=
    make K anc t' addr hu' Y trans Ω _ (inv_pos.mpr l)
  obtain ⟨C,D,_,_,_,_,B,Q,hb,qr⟩ := average F P layer
  obtain ⟨X,hx⟩ := reconstruct B hb
  let i : (places K t) ↪ (places K t') :=
    ⟨fun v => ⟨v.val, mem_places.mpr (le (mem_places.mp v.property))⟩,
      fun _ _ eq => Subtype.ext (congrArg (fun v : places K t' => v.val) eq)⟩
  obtain ⟨surface,sl⟩ := Trim.surface i hx
  have ok : Q.rate * Real.log r = 1 := by rw [qr, pr, inv_mul_cancel₀ l.ne']
  obtain ⟨book,bl⟩ := flags n Q ok
  exact ⟨{ C := C, D := D, surface := surface, surface_law := sl, flags := book, flags_law := bl }⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
