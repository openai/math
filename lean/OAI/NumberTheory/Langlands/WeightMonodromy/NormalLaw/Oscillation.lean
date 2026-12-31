module

public import OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw.Data
public import OAI.NumberTheory.Langlands.PNT.OscPNT.Osc
import OAI.NumberTheory.Langlands.EulerData.Algebra
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.RootsBase

/-!
# Twisted Euler prime law gives geometric sharp cutoff
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw

open PNT EulerData Filter

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)}
  {ι : QpBar p ≃+* ℂ} {w : ℤ} {D : EulerData F}

theorem Presents.primeCoeff (h : Presents D X ι w)
    (v : FinPlace F) (hv : X.Good v) :
    primeCoeff (D.translate (w / 2)) v
      = ((v.q : ℝ) ^ (-(w : ℝ) / 2)) • ι (X.aFrobTrace v) := by
  rw [PNT.primeCoeff, roots_translate, h.roots hv, Multiset.map_map,
    Function.comp_def, Multiset.sum_map_mul_left,
    ← map_multiset_sum, FRep.aFrobRoots, X.sum_roots, FRep.aFrobTrace,
    Complex.real_smul, Complex.ofReal_cpow (by positivity)]
  push_cast
  rw [neg_div]

theorem twisted [PeriodRings] [OscPNT] (H : Presentations) : TwistedPrimeTheorem where
  geo ι w _ hg hs hw := by
    obtain ⟨D, h⟩ := H _ ι w hg hs hw
    refine HasTwistedPrimeLaw.congr (OscPNT.law h.admissible h.onLine) ?_
    exact hg.finitelyRamified.eventually_good.mono (fun v => h.primeCoeff v)

end OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw
