module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.PayAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Flock
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ripens
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Modulus

/-! # Estimates at samples -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open _root_.Filter

open Teller Supply Wall PIT

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I L : Type} {S : Theme I} {U : UFrame I} {W : UFrame L}
    {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {x : Years K S} {π : (W.bind Z).Reindex U}
    {F : Face} {m : S.Records} {R : Roster} {S' : Wall.Shape R}
    {Q : Counter S' F}

omit [Serre.Available.{0}] in
lemma Bright.row_reserve (v : x.Bright U m F) (π : (W.bind Z).Reindex U) (r : ℚ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in W.f,
      Reserve ((rowRec π m i).station (Z i) F)
        ((x.rowYears π i).machine (rowRec π m i)) r b :=
  let ⟨_,v⟩ := v
  let ⟨b,p,t⟩ := v.rank_bound (r : ℝ)
  ⟨b,p,W.eventually_bind.mp (π.tendsto.eventually t)⟩

lemma Flock.ripens [Counter.PayAPI] {P} (f : x.Flock π F m Q P)
    (v : x.Bright U m F) :
    Scene.Ripens W (x.sheaves π F m) P := by
  obtain ⟨n,δ,t,a⟩ := f
  have q : Q.Healthy :=
    let ⟨_,_,_,h,_⟩ := a.exists
    let ⟨_,_,f,_⟩ := h.fits
    f.healthy
  intro j
  obtain ⟨r,_,e⟩ := Counter.PayAPI.pay q n j
  obtain ⟨b,p,s⟩ := v.row_reserve π r
  obtain ⟨k,budget⟩ := e b p.le
  exact ⟨k,δ,t,(a.and s).mono fun _ h => budget h.1 h.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
