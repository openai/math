module

public import OAI.NumberTheory.ShaAV.MX.Path.Arc
public import OAI.NumberTheory.ShaAV.Analytic.Defs
public import OAI.NumberTheory.ShaAV.Metric.Slack

/-!
# Admissible power series

An admissible series over a number field has coefficients in the field,
is convergent on some disc at every place, and has integral coefficients
away from finitely many primes. Here we encode the last two properties by
a single uniform Gauss bound with a slack factor (almost everywhere 1).

This notion is used only for *fixed* data: e.g. a path of centers is chosen
once for all relevant values of packet length and probe depth.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.ShaFiniteness MvPowerSeries

namespace SAV

variable {σ : Type*}

/-- Admissibility of a power series over a field. -/
structure Adm (K : Amb) (f : MvPowerSeries σ ℂ) : Prop where
  mem (d) : coeff d f ∈ K
  gauss : ∃ C : Slack, ∀ w : World, w.Gauss (fun _ => (C w)⁻¹) f (C w)

lemma Adm.cc {K : Amb} {f : MvPowerSeries σ ℂ} (hf : Adm K f) :
    constantCoeff f ∈ K :=
  hf.mem 0

lemma Adm.mono {K L : Amb} {f : MvPowerSeries σ ℂ} (hf : Adm K f) (h : K ≤ L) :
    Adm L f :=
  ⟨fun d => h (hf.mem d), hf.gauss⟩

namespace PV.Inf

variable {X : PV}

/-- Arc with admissible coordinate series. -/
structure Adm (K : Amb) (p : X.Arc σ) : Prop where
  coord (i) : SAV.Adm K (p.coord i)

lemma Adm.mono {K L : Amb} {p : X.Arc σ} (hp : p.Adm K) (h : K ≤ L) :
    p.Adm L :=
  ⟨fun i => (hp.coord i).mono h⟩

end PV.Inf
end SAV
