module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Effectivity
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction.Rational
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.PiCopies
import OAI.NumberTheory.Langlands.FRep.Subrep
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Ordinary first traces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction

open _root_.Filter

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {p : ℕ} [Fact p.Prime]

open FRep

variable [PeriodRings] [GeoAPI]

theorem pi_signal {I : Type} [Fintype I] {X : I → FRep (QpBar p) (AbsGal K)}
    {a : Track p F} (h : ∀ i, Signal a (X i)) : Signal a (pi X) where
  geom s := geometric_pi_iff.mpr fun i => (h i).geom s
  eff s d τ j := by
    rw [ht_pi (fun i => (h i).geom s),Multiset.mem_sum]
    rintro ⟨i,-,hi⟩
    exact (h i).eff s d τ j hi
  far := by
    contrapose!
    exact fun notSep => geometric_pi_iff.mpr fun i =>
      by_contra fun hn => notSep ((h i).far hn)

variable [Detection] {X : FRep (QpBar p) (AbsGal F)}

theorem trace_signal (ok : X.TraceOK) :
    Signal (Track.all X.aFrobTrace) X := by
  have eq : listen (Chorus.single X) = Track.all X.aFrobTrace := by
    simp [listen,Chorus.char_single]
    rfl
  rw [←eq]
  obtain ⟨I,_,Y,m,hs,_,pos,i⟩ := ok.semisimple.exists_iso_pi_copies
  refine Signal.embeds ?_ (Iso.embeds i)
  refine pi_signal fun j => pi_signal fun _ =>
    detect (c:=Chorus.single X) (fun _ => ok) _ (hs j) ?_
  have nz := ((hs j).embeds_iff.mp (embeds_of_pi_copies pos i j)).ne'
  simpa [entry,Chorus.single]

theorem ordinary : EffectivityTheorem where
  geometric ok h := (trace_signal ok).geom (by rw [Track.all_density]; exact h)
  effective ok h d := (trace_signal ok).eff
    (by rw [Track.all_density]; exact h) (by rw [Track.all_density]; exact d)

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction
