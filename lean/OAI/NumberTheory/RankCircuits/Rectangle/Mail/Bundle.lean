/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Mail.Dispatch
public import OAI.NumberTheory.RankCircuits.Rectangle.Lanes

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

variable {L : Type}

def cast (P : WPrism v J) (x : L → 𝓞 K) := fun i => P.κ (x i)

lemma cast_lat (x : L → 𝓞 K) : cast P x ∈ lanes L X.lat :=
  mem_lanes.mpr (fun i => by rw [cast,P.κ_of]; exact P.ι_lat _ _)

lemma sum_blend [Fintype α] (c : α → P.R) (x : α → L → 𝓞 K) :
    P.blend c x = ∑ a, Over.ofL K (c a) • cast P (x a) := by
  ext i; rw [P.blend_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun a _ => (Algebra.smul_def (Over.ofL K (c a)) (P.κ _)).symm)

variable {R : Ray P S} {w : World S p α}

lemma solo [IsGalois ℚ K] [Fintype α] {h c} (fit : R.Fits h) (hc : c ∈ R.palette h w)
    {x : α → L → 𝓞 K} (tag : ∀ σ i, X.Posted R w σ (fun a => x a i)) :
    P.blend c x ∈ lanes L X.ghost ⊔ lanes L (P.crate R.D.k R.D.d) := by
  rw [lanes_sup,mem_lanes]
  intro i; rw [blend_apply]
  exact X.dispatch fit hc (fun a => mem_lanes.mp (X.cast_lat (x a)) i) one_ne_zero (t := 1)
    (fun σ => tag σ i) (by simp)

variable [Fintype L] {X}
variable {r : (L → P.F) →ₗ[P.T] (L → P.F)} {A : Gal(K/ℚ) → Matrix L L K}


lemma Letter.label (h : X.Letter r A) {σ} {d : ℕ} (int : Integral ((d : K) • A σ)) (x) (i) :
    P.atX (X.beta σ) (P.κ (Track.act ((d : K) • A σ) x i)) =
    P.atX (X.beta σ) (d * r (cast P x) i) := by
  obtain ⟨B,rfl,g⟩ := h
  rw [congrFun (Track.coe_act int x) i,Matrix.smul_mulVec]
  change _ = P.atX (X.beta σ) (d * B.mulVec (cast P x) i)
  unfold beta
  simp [Matrix.mulVec,dotProduct,cast,fun j => g i j σ]

lemma Letter.duo [IsGalois ℚ K] [Fintype α] (letter : X.Letter r A)
    {h c} (fit : R.Fits h) (hc : c ∈ R.palette h w)
    {t : P.T} (clear : ∀ x ∈ lanes L X.lat, P.ι t • r x ∈ lanes L X.lat)
    {d : ℕ} (hd : d ≠ 0) (int : ∀ σ, Integral ((d : K) • A σ))
    {x y : α → L → 𝓞 K} (tag : ∀ σ i, X.Posted R w σ
      (fun a => d * y a i - Track.act ((d : K) • A σ) (x a) i)) :
    P.ι t • (P.blend c y - r (P.blend c x)) ∈ lanes L X.ghost ⊔ lanes L (P.crate R.D.k R.D.d) := by
  let z := fun a => P.ι t • (cast P (y a) - r (cast P (x a)))
  have lat (a) : z a ∈ lanes L X.lat := by
    simp only [z,smul_sub]
    refine sub_mem (mem_lanes.mpr (fun i => ?_)) (clear _ (X.cast_lat _))
    rw [Pi.smul_apply,smul_eq_mul,← Algebra.smul_def]
    exact X.lat.smul_mem t (mem_lanes.mp (X.cast_lat _) i)
  have e : P.ι t • (P.blend c y - r (P.blend c x)) = ∑ a, Over.ofL K (c a) • z a := by
    simp only [sum_blend,map_sum,map_smul,← Finset.sum_sub_distrib,Finset.smul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    unfold z
    rw [smul_comm (Over.ofL K (c a)) (P.ι t)]
    exact congrArg _ (smul_sub ((Over.ofL K (c a)) : P.T) (cast P (y a)) _).symm
  rw [e,lanes_sup,mem_lanes]
  intro i
  simp only [Finset.sum_apply,Pi.smul_apply,Algebra.smul_def]
  refine X.dispatch fit hc (fun a => mem_lanes.mp (lat a) i) hd (t := t)
    (fun σ => tag σ i) (fun σ a => ?_)
  push_cast
  simp only [z,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
    map_mul,map_sub,map_natCast,letter.label (int _)]
  unfold cast
  ring

end Cabin
end OAI.NumberTheory.RankCircuits.Square
