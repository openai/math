module

public import OAI.NumberTheory.ShaAV.AV.Basic
public import OAI.NumberTheory.ShaAV.Inf.Arc

/-!
# Conjugating formal points

A coordinatewise Galois action on arcs. Stability ensures this still lies on the variety.
This is the same convention as for ordinary points (`PV.act`).

-/

@[expose] public section
noncomputable section

namespace SAV.PV.Inf

open OAI.NumberTheory.ShaFiniteness
open MvPolynomial hiding X map eval

variable {X : PV} {σ : Type*} {K L : Amb} {g : AutC} {p : X.Arc σ}

/-- Arc coordinates lie in `K⟦σ⟧`. -/
def Rat (p : X.Arc σ) (K : Amb) : Prop :=
  ∀ i d, MvPowerSeries.coeff d (p.coord i) ∈ K

open Classical in
/-- Coordinatewise conjugation, leaving the input unchanged if outside X. -/
def act (p : X.Arc σ) (g : AutC) : X.Arc σ :=
  if h : ∃ q : X.Arc σ, ∀ i, q.coord i = MvPowerSeries.map (g : ℂ →+* ℂ) (p.coord i)
  then h.choose else p

lemma Rat.base (h : p.Rat K) : X.Rat K p.base := fun i => by
  simpa using h i 0

lemma Rat.mono (h : p.Rat K) (hKL : K ≤ L) : p.Rat L := fun i d => hKL (h i d)

lemma act_eq {q : X.Arc σ}
    (h : ∀ i, q.coord i = MvPowerSeries.map (g : ℂ →+* ℂ) (p.coord i)) :
    p.act g = q := by
  unfold act
  split
  · rename_i he
    exact ext fun i => (he.choose_spec i).trans (h i).symm
  · rename_i hn
    exact (hn ⟨q,h⟩).elim

lemma Rat.act (h : p.Rat K) (hg : Fixes g K) : p.act g = p :=
  act_eq fun i => MvPowerSeries.ext fun d => by
    rw [MvPowerSeries.coeff_map]
    exact (hg _ (h i d)).symm

lemma map_series_algebraMap (g : AutC) (c : ℂ) :
    MvPowerSeries.map (g : ℂ →+* ℂ) (algebraMap ℂ (MvPowerSeries σ ℂ) c) =
      algebraMap ℂ (MvPowerSeries σ ℂ) (g c) := by
  simp [MvPowerSeries.algebraMap_apply]

private lemma map_aeval_inv {ι R : Type*} [CommRing R] [Algebra ℂ R]
    (f : R →+* R) (hf : ∀ c, f (algebraMap ℂ R c) = algebraMap ℂ R (g c))
    (v : ι → R) (P : MvPolynomial ι ℂ) :
    aeval (fun i => f (v i)) P =
      f (aeval v (MvPolynomial.map (g.symm : ℂ →+* ℂ) P)) := by
  rw [map_aeval, eval₂Hom_map_hom,
    show (f.comp (algebraMap ℂ R)).comp (g.symm : ℂ →+* ℂ) = algebraMap ℂ R from
      RingHom.ext fun c => by
        change f (algebraMap ℂ R (g.symm c)) = _
        rw [hf, g.apply_symm_apply]]
  rfl

lemma act_lead (hg : X.Stable g) (x : X) : X.lead (X.act g x) = X.lead x := by
  refine Normalized.unique ((X.normalized (X.act g x)).choose_spec) ⟨?_, ?_⟩
  · rw [hg.coord_act, X.coord_lead, map_one]
  · intro j hj
    rw [hg.coord_act, X.coord_before x hj, map_zero]

lemma act_ev (hg : X.Stable g) (P : MvPolynomial X.ι ℂ) (x : X) :
    X.ev P (X.act g x) = g (X.ev (MvPolynomial.map (g.symm : ℂ →+* ℂ) P) x) := by
  change aeval (X.coord (X.act g x)) P = _
  rw [show X.coord (X.act g x) = fun i => g (X.coord x i) from funext (hg.coord_act x)]
  exact map_aeval_inv (g := g) (g : ℂ →+* ℂ) (fun _ => rfl) (X.coord x) P

private lemma act_spec (p : X.Arc σ) (hg : X.Stable g) :
    (p.act g).base = X.act g p.base ∧
    ∀ i, (p.act g).coord i = MvPowerSeries.map (g : ℂ →+* ℂ) (p.coord i) := by
  let q : X.Arc σ :=
    { base := X.act g p.base
      coord := fun i => MvPowerSeries.map (g : ℂ →+* ℂ) (p.coord i)
      reduce := fun i => by
        rw [Aug.res_series, MvPowerSeries.constantCoeff_map, constantCoeff_coord, hg.coord_act]
        rfl
      norm := by rw [act_lead hg, p.norm, map_one]
      vanish := by
        intro d P hp h
        rw [map_aeval_inv _ (map_series_algebraMap g),
          p.vanish (hp.map _) _, map_zero]
        intro x
        have e : X.ev P (X.act g x) = 0 := by
          change aeval _ P = _
          simpa using h (X.act g x)
        rw [act_ev hg, map_eq_zero] at e
        change aeval _ _ = _ at e
        simpa using e }
  rw [show p.act g = q from act_eq fun _ => rfl]
  exact ⟨rfl, fun _ => rfl⟩

lemma act_base (p : X.Arc σ) (hg : X.Stable g) :
    (p.act g).base = X.act g p.base := (act_spec p hg).1

lemma act_coord (p : X.Arc σ) (hg : X.Stable g) (i : X.ι) :
    (p.act g).coord i = MvPowerSeries.map (g : ℂ →+* ℂ) (p.coord i) :=
  (act_spec p hg).2 i

lemma act_aeval (p : X.Arc σ) (hg : X.Stable g) (P : MvPolynomial X.ι ℂ) :
    aeval (p.act g).coord P =
      MvPowerSeries.map (g : ℂ →+* ℂ)
        (aeval p.coord (MvPolynomial.map (g.symm : ℂ →+* ℂ) P)) := by
  rw [show (p.act g).coord = fun i => _ from funext (p.act_coord hg)]
  exact map_aeval_inv _ (map_series_algebraMap g) _ _

lemma map_series_inverse (g : AutC) (r : MvPowerSeries σ ℂ) :
    MvPowerSeries.map (g : ℂ →+* ℂ) (Ring.inverse r) =
      Ring.inverse (MvPowerSeries.map (g : ℂ →+* ℂ) r) := by
  apply Aug.map_inverse_of
  rw [Aug.isUnit_iff, Aug.isUnit_iff, Aug.res_series,
    MvPowerSeries.constantCoeff_map, Aug.res_series]
  exact fun h h0 => h (by rw [h0, map_zero])

lemma act_aff (p : X.Arc σ) (hg : X.Stable g) (i j : X.ι) :
    (p.act g).aff i j = MvPowerSeries.map (g : ℂ →+* ℂ) (p.aff i j) := by
  rw [aff, aff, act_coord p hg, act_coord p hg, map_mul, map_series_inverse]

lemma lift_act (hg : X.Stable g) (x : X) :
    (X.lift x : X.Arc σ).act g = X.lift (X.act g x) := by
  ext i : 1
  rw [act_coord _ hg, lift_coord, lift_coord, hg.coord_act, map_series_algebraMap]

lemma coeff_mem_iff_fixed {r : MvPowerSeries σ ℂ} :
    (∀ d, MvPowerSeries.coeff d r ∈ K) ↔
      ∀ g : AutC, Fixes g K → MvPowerSeries.map (g : ℂ →+* ℂ) r = r := by
  constructor
  · exact fun h g hg => MvPowerSeries.ext fun d => by
      rw [MvPowerSeries.coeff_map]
      exact hg _ (h d)
  · exact fun h d => mem_iff_fixed.mpr fun g hg => by
      have e := congrArg (MvPowerSeries.coeff d) (h g hg)
      rw [MvPowerSeries.coeff_map] at e
      exact e

lemma rat_lift {x : X} (hx : X.Rat K x) : (X.lift x : X.Arc σ).Rat K :=
  fun i => coeff_mem_iff_fixed.mpr fun g hg => by
    rw [lift_coord, map_series_algebraMap, hg _ (hx i)]

lemma rat_iff (h : X.Defined K) :
    p.Rat K ↔ ∀ g, Fixes g K → p.act g = p := by
  constructor
  · exact fun hp g hg => hp.act hg
  · exact fun hp i => coeff_mem_iff_fixed.mpr fun g hg => by
      rw [← act_coord p (h hg), hp g hg]

lemma Rat.aff (hp : p.Rat K) (i j : X.ι) :
    ∀ d, MvPowerSeries.coeff d (p.aff i j) ∈ K :=
  coeff_mem_iff_fixed.mpr fun g hg => by
    rw [Inf.aff, map_mul, map_series_inverse,
      coeff_mem_iff_fixed.mp (hp i) g hg, coeff_mem_iff_fixed.mp (hp j) g hg]

end SAV.PV.Inf
