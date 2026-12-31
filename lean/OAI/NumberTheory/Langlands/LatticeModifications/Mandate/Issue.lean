module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Head
import OAI.NumberTheory.Langlands.LatticeModifications.CrownDawn

/-!
# Issuing a heading

No source of poses beyond site eligibility is needed here. We give:
* a criterion for beginning with an exact signet and a sufficiently high floor;
* a plain existence theorem via arbitrarily small residual scales, also
  compatible with salt on any subsequent eligible heading.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}


open Filter
variable {c : Census}

private lemma exists_high {g : Rise l Unit} (b : Signet l Unit) (m : Threshold) :
    ∀ᶠ n in atTop, (Diadem.mk (g := g) b n).High m := by
  change ∀ᶠ n in atTop, ∀ d, m (g.shape d) ≤ n
  exact eventually_all.mpr fun _ => eventually_ge_atTop _

namespace Site.Good

lemma neutral (hp : P.Good) : P.s.Neutral := hp.legal.neutral


lemma issue_fixed (hp : P.Good) (hc : c.Basic) (m : Threshold) {n : P.s.Neutral}
    (D : Diadem (P.s.rise n)) (dc : D.High c.min) (dm : D.High m)
    (funded : D.stamp.Funded) (fits : D.Fits (P.s.stamps n)) :
    ∃ k : Crown D, (Head.mk n D k : Head P).Enough c m :=
  let ⟨k,h⟩ := hc.issue D (D.stamp.opens_of_ordinary (fun _ => hp.sane.ordinary)) dc
  ⟨k, ⟨⟨funded,fits,h⟩,dm⟩⟩

lemma issue_late (hp : P.Good) (hc : c.Basic) (m : Threshold) {n : P.s.Neutral}
    {b : Signet l Unit} (funded : b.Funded) (fits : b.Fits (P.s.stamps n)) :
    ∀ᶠ d in atTop, ∃ k, (Head.mk n ⟨b,d⟩ k : Head P).Enough c m :=
  ((exists_high b _).and (exists_high b _)).mono (fun _ h =>
    issue_fixed hp hc m _ h.1 h.2 funded fits)

lemma exists_head [SpringAPI] (hp : P.Good) (hc : c.Basic) (m : Threshold) :
    ∃ H : Head P, H.Enough c m := by
  obtain ⟨_,fit⟩ := (Signet.fits_residual _ (P.s.stamps hp.neutral)
    (fun _ => standard hp)).exists
  obtain ⟨_,_,hk⟩ := (issue_late hp hc m (Signet.funded_scale _ rfl) fit).exists
  exact ⟨_,hk⟩

end Site.Good

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
