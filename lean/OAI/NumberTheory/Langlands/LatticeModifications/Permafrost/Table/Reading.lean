module

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Sky.Forecast
import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Echo

/-! # Sampling with a robust sleeve -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table

open scoped Ac
open DG Emission Exchange Borealis Pair
open Supply PIT Stereo Pair.Illum
variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p₀ : Nat.Primes} {l : S.Scope p₀} {g : Rise l Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]
  {T : Table g f U} {e : Spool f U}

open Filter
open scoped _root_.Topology
variable (H : T.Sky) (y : T.Y e) (ψ : y.hall.cat → ℂ)

abbrev quoteFee (p : T.Pulse) :=
  Glacier.Quote p.k U T.G T.a T.recd T.c y.O.root ψ

variable (φ : ℂ →L[ℝ] ℝ)

def Sky.Bounded : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℚ in atTop, ∀ p, H.y p →
    ∀ fee, quoteFee y ψ p n fee → |φ fee| ≤ C * (n : ℝ)^T.m

variable {H y ψ φ} [HaveLocale]

lemma Sky.Forecast.sample {a : ℝ} {Ω : Worth.Mask S} {r : Offset S.n K → ℂ}
    (fc : H.Forecast y ψ a Ω r)
    (pos : 0 < T.m) (nz : a ≠ 0) (bd : H.Bounded y ψ φ)
    (g : Offset S.n K) (hg : g ∈ closure (Ω : Set _))
    (w : S.FanMap) (robust : ∀ᶠ h in 𝓝 g, w.Slides H.x.v h) :
    ∃ z : ℝ, φ (r g) = (a * T.m.factorial) * z ∧
    ∃ u : ℝ → ℝ, Tendsto u atTop (𝓝 z) ∧
      ∃ᶠ n : ℚ in atTop, 0 < n ∧
        ∃ p, H.y p ∧ w.Sub p.v ∧ p.v.mass = H.x.v.mass ∧
          ∃ fee, quoteFee y ψ p n fee ∧ φ fee = (n : ℝ)^T.m * u n := by
  let b := a * (T.m.factorial : ℝ)
  have nb : b ≠ 0 := mul_ne_zero nz (by exact_mod_cast T.m.factorial_ne_zero)
  refine ⟨φ (r g) / b, (mul_div_cancel₀ _ nb).symm, ?_⟩
  apply compress (P := fun n z => 0 < n ∧ ∃ p, H.y p ∧ w.Sub p.v ∧
    p.v.mass = H.x.v.mass ∧ ∃ fee, quoteFee y ψ p n fee ∧ φ fee = (n : ℝ)^T.m * z)
  intro N δ hδ
  obtain ⟨C,hC,bc⟩ := bd
  obtain ⟨R,hR⟩ := eventually_atTop.mp bc
  obtain ⟨ε,hε,V,hV,t⟩ := echo_beat U T.G T.a T.recd T.c y.O.root ψ φ
    (φ (r g) / b) pos hC (max R N) δ hδ
  have hv : ∀ᶠ x in 𝓝 (g,r g), w.Slides H.x.v x.1 ∧ φ x.2 / b ∈ V :=
    (continuous_fst.continuousAt.tendsto.eventually robust).and
      (((φ.continuous.comp continuous_snd).div_const b).continuousAt hV)
  obtain ⟨h,p,hp,sh,v,beat,slide,near⟩ := fc.reads g hg _ hv ε hε
  change φ ((b : ℂ) * v) / b ∈ V at near
  rw [← Complex.real_smul, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ nb] at near
  obtain ⟨n,hn,np,fee,q,d⟩ := t _ _ beat near fun n hn =>
    hR n ((le_max_left ..).trans hn.le) p hp
  refine ⟨n,(le_max_right ..).trans_lt hn,_,⟨np,p,hp,?_,sh.mass l,fee,q,?_⟩,d⟩
  · apply FieldSetup.FanMap.slides_one.mp
    simpa using slide.mul sh.1
  · exact (mul_div_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast np.ne'))).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table
