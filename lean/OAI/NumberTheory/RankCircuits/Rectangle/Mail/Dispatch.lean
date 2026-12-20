/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.HueLink
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Letter

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

open Spectrum DeskTheory WPrism.Ray
variable {S : Scene} {α : Type}

namespace Cabin
variable {P} (X : Cabin P)

/-- Tag at (j,m,σ) -/
def Posted (R : Ray P S) (w : World S p α) (σ : Gal(K/ℚ)) (f : α → 𝓞 K) :=
  P.overMap w.M.A (X.beta σ) ∣ wave w R.E R.c f

variable [IsGalois ℚ K]
variable {R : Ray P S} {w : World S p α}

lemma combine_over {y : Over K (W p w.M.A)}
    (div : ∀ σ, P.overMap w.M.A (X.beta σ) ∣ y) :
    P.overMap w.M.A X.code ∣ y := by
  let f : Gal(K/ℚ) ↪ Node K J := ⟨fun σ => (X.j,σ), fun _ _ e => congrArg Prod.snd e⟩
  have := (P.prod_overMap_beta_dvd (Finset.univ.map f) (fun _ => X.m) y).mpr
    (fun _ h => by obtain ⟨σ,_,rfl⟩ := Finset.mem_map.mp h; rw [← map_pow]; exact div σ)
  rw [code,←P.prod_B, map_prod]
  simp only [Finset.prod_map,←map_pow] at this
  exact this

variable [Fintype α]


lemma overcast_branch {d : ℕ} (hd : d ≠ 0) {t : P.T} {x : α → P.T}
    {σ f} (tag : X.Posted R w σ f)
    (relation : ∀ a, P.atX (X.beta σ) (d * P.ι (x a)) =
      P.atX (X.beta σ) (P.ι t * P.κ (f a))) :
    P.overMap w.M.A (X.beta σ) ∣ R.overcast w x := by
  rw [beta,B,map_pow]
  refine P.beta_cancel _ d (by simpa) _ _ ?_
  rw [←map_pow, show P.β (X.j,σ)^X.m = X.beta σ by rfl]
  apply (dvd_sub_left (dvd_mul_of_dvd_right tag (P.overMap w.M.A t))).mp
  rw [← R.of_wave]
  simp only [overcast,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.dvd_sum (fun a _ => ?_)
  rw [Function.comp_apply,mul_smul_comm,mul_smul_comm,← smul_sub,
    ←map_mul,←map_mul,←map_sub]
  erw [Algebra.smul_def (R.flare w a) (P.overMap w.M.A _)]
  refine dvd_mul_of_dvd_right (map_dvd _ ((P.atX_ι (P.clean_B ..) _).mp ?_)) _
  rw [map_mul P.ι,map_natCast,map_mul P.ι,←P.κ_of]
  exact relation a

lemma dispatch {h c} (fit : R.Fits h) (hc : c ∈ R.palette h w)
    {x : α → P.F} (lat : ∀ a, x a ∈ X.lat)
    {d : ℕ} (hd : d ≠ 0) {t : P.T} {f : Gal(K/ℚ) → α → 𝓞 K}
    (tag : ∀ σ, X.Posted R w σ (f σ))
    (relation : ∀ σ a, P.atX (X.beta σ) (d * x a) =
      P.atX (X.beta σ) (P.ι t * P.κ (f σ a))) :
    ∑ a, P.ι (Over.ofL K (c a)) * x a ∈ X.ghost ⊔ P.crate R.D.k R.D.d := by
  choose y e using fun a => P.mem_lat.mp (lat a)
  have div : P.overMap w.M.A X.code ∣ R.overcast w y := by
    refine X.combine_over (fun σ => X.overcast_branch hd (t := t) (tag σ) (fun a => ?_))
    rw [←relation,map_mul,map_mul _ _ (x a)]
    exact congrArg _ (P.atX_mono (P.B_dvd ..) (e a).symm)
  have on : P.On X.code (X.ghost ⊔ P.crate R.D.k R.D.d) := le_sup_left
  refine on.of_eq ?_ (R.hue_cast fit hc div)
  rw [undercast,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  erw [Algebra.smul_def (c a) (y a)]
  rw [map_mul P.ι,map_mul,e,map_mul]
  rfl
end Cabin
end OAI.NumberTheory.RankCircuits.Square
