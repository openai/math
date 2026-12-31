module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Berry
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Jubilee.Manifest
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Month
public import OAI.NumberTheory.Langlands.LatticeModifications.Alloy

/-!
# From picker sales to Berry-compatible earnings

At a Jubilee appointment the Month has already used the picker's
price. It is enough that each chosen sale have an Alloy witness.
There is no need to review the process of making the choices here.
No new end requirement beyond appointment validity and polish of
the envelope.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Peak PIT Wall Supply Mandate Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {M : Machine I}
    (j : Jubilee P) (r : Cab M P) (z : Job M)

abbrev scene : Course j.σ M where
  wharf := z.wharf r.wheel
  turret := j.R
  mask := r.paid.mask
  feather := P.feather
  d := j.L.overhead
  i := j.i

lemma area_envelope :
    Area (j.envelope r z) (Worth.mass j.Ω j.Ω) := by
  have k (t : j.R.T) : ∑' m, Worth.mass j.Ω (j.scope.cell (t := t) m) = Worth.mass j.Ω j.Ω := by
    let : Fintype (j.R.M t) := Fintype.ofFinite _
    rw [tsum_fintype]
    exact j.scope.sum_mass t
  exact tendsto_const_nhds.congr (fun t => (k t).symm)

variable (paint : Worth.Paint S r.wheel)

abbrev cycle (k : (j.arena r z).Pick) (u : j.e.O.Sale) :
    Arena.Month (j.envelope r z) k :=
  (j.Q r).month paint j.frame j.prices k u

abbrev season (u : (j.arena r z).Pick → j.e.O.Sale) :
    Arena.Appointment (j.envelope r z) :=
  (j.Q r).appointment paint j.frame j.prices u

lemma selected_month (k) {u : j.e.O.Sale}
    (ok : (cycle j r z paint k u).Valid) (choose : j.σ.Selected u) :
    ∃ ν, j.σ.A.D.Average ν ∧
      (scene j r z).Tinted (cycle j r z paint k u) ν ∧ Marginal j.σ ν := by
  obtain ⟨ν,a,rfl⟩ := choose
  refine ⟨ν, a.toAverage, ⟨?_, ?_⟩, fun _ _ h => a.leg _ _ h⟩
  · exact inv_mul_cancel₀ ok.ready.window.ne'
  · exact ⟨(cycle j r z paint k (j.σ.sale ν)).q,rfl⟩

theorem payroll [Serre.Available.{0}] [BerryAPI]
    (sound : j.σ.Sound) (polish : (j.envelope r z).Polish)
    {u : (j.arena r z).Pick → j.e.O.Sale} {n}
    (ok : (season j r z paint u).Valid n) (choose : ∀ k, j.σ.Selected (u k)) :
    (scene j r z).Pays (j.envelope r z) (Worth.mass j.Ω j.Ω) :=
  BerryAPI.pays (a := season j r z paint u) sound ok.mount polish
    ⟨ok.month,
      fun k => selected_month j r z paint k (ok.month k) (choose k),
      area_envelope j r z⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
