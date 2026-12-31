module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.RamRigidity

import OAI.NumberTheory.Langlands.FundamentalCurve.Ram.Classes
import OAI.NumberTheory.Langlands.FinPlace.InertiaFix
import OAI.NumberTheory.Langlands.GaloisLevel
import OAI.NumberTheory.Langlands.PNT.ClosureDensity

/-! # Ramification matching in field language -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

theorem RamRigidity.proved : RamRigidity := by
  have := PNT.frobeniusDensity
  intro e stage
  apply Ram.Matches.inner
  intro p H n o
  have key (K : Subgroup (AbsGal ℚ)) (n : K.Normal)
      (F : NFLevel ℚ) (h : F.emb.range = K) : Ram.Good p K ↔ p.Unram F.K := by
    have eq := p.unramOf_iff_loc F.emb
    rw [h, K.normalCore_eq_self, Subsingleton.elim F.emb.base (algebraMap ℚ F.K),
      FinPlace.unramOf_algebraMap] at eq
    exact eq.symm
  obtain ⟨E, hE⟩ := NFLevel.exists_level H o
  obtain ⟨F, hF⟩ := NFLevel.exists_level (H.comap e.toMonoidHom) (o.preimage e.continuous)
  rw [key _ (n.comap _) F hF, key _ n E hE]
  exact stage _ _ F.emb E.emb (fun g => by
    change g ∈ F.emb.range ↔ e g ∈ E.emb.range
    rw [hF, hE]
    rfl) p

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
