module

public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.LocalCosts
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.FinitePlaceBounds
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.GeometricMean
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.SharpBounds

/-!
## Harvesting the malls

Use the PeriodRelations and IteratedPeriods harvests to get quotes with splittings, hence
the envelope. Keep the malls for use in the adelic proof.

`solvent` argument in `PadicSchanuel.LocalWeights.FinitePlaceBounds` adapted for the harvest.
Field-range tricks as in RationalTests.Glass and Exponential.CM.Label.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice ExactCosts HeightBound Arith
open scoped Classical Matrix Kronecker

variable {K : Type} [Field K]
variable {I X Y Z : Type}

variable (B : ConicProfile K)

lemma stable : Stable B.z :=
  Places.Coupling.TightConic.stable ⟨B.tight,B.conic⟩

/-- The field for applying the harvests. -/
def core : Subfield ℂ := B.incl.fieldRange

def gate : K ≃+* core B := B.incl.rangeRestrictFieldEquiv
def send : K →+* core B := gate B
def recv : core B →+* K := (gate B).symm

lemma recv_send (x) : recv B (send B x) = x := (gate B).symm_apply_apply _
lemma send_recv (x) : send B (recv B x) = x := (gate B).apply_symm_apply _

lemma cold_send (L : Layout Plane X) (x) :
    cold B.z L (send B ∘ x) = B.ρ L x := rfl

lemma feed (y : X → core B) : ∃ x : X → K, send B ∘ x = y :=
  ⟨recv B ∘ y, funext fun _ => send_recv ..⟩

lemma send_error (x : X → K) (n : ℕ) (z) :
    send B ∘ (tpow x n - z) = tpow (send B ∘ x) n - send B ∘ z := by
  ext; simp [tpow]

lemma send_zero : send B ∘ (0 : X → K) = 0 := funext fun _ => map_zero _

private lemma wide [Finite X] (L : Layout Plane X) :
    ∃ s : Finset Plane, L.supp ⊆ s ∧ 0 < B.z.overhead s := by
  let t := L.finite_supp.toFinset
  obtain ⟨s,st,e⟩ := Infinite.exists_superset_card_eq t (max t.card 2) (le_max_left ..)
  exact ⟨s, fun _ h => st (by simpa [t]), B.tight.pos (by rw [e]; exact le_max_right ..)⟩

variable [NumberField K]

instance : NumberField (core B) :=
  NumberField.of_ringEquiv _ _ (gate B)

variable (a : NumberField.InfinitePlace K) (c : FinPlace K)
open OAI.NumberTheory.Transcendence.PadicSchanuel

def sun : core B →+* ℂ := a.embedding.comp (recv B)

omit [NumberField K] in
lemma sun_send (x) : sun B a (send B x) = a.embedding x := by
  rw [sun,RingHom.comp_apply,recv_send]

lemma F_sun [Fintype X] [Nonempty X] (x : X → K) :
    F (.inf a) x = obs (some (sun B a)) (send B ∘ x) := by
  simp [F_inf,obs,Function.comp_def,sun_send]

def ore : FinPlace (core B) := c.comap (recv B)

lemma ore_send (x) : (ore B c).abv (send B x) = c.abv x := by
  rw [ore, FinPlace.abv_comap,recv_send]

lemma F_ore [Fintype X] (x : X → K) :
    F (.fin c) x = (ore B c).place.abvMax (send B ∘ x) := by
  simp [F,Place.abvMax,ore_send]

section
variable [Fintype X] [Fintype Y] (L : Layout Plane X) (N : Layout Plane Y)
variable (M : Matrix X Y K) (y : Y → K)

private lemma sun_action :
    Transform B.z (some (sun B a)) 1 N (send B ∘ y) L (send B ∘ (M *ᵥ y))
      (B.ρ (L.prod N) (vec M) * op (.inf a) M ^ (1 : ℝ)) := by
  refine Transform.sure (M.map (send B)) le_rfl ?_ (funext ((send B).map_mulVec M y)).symm
  have e : (M.map (send B)).map (sun B a) = M.map a.embedding :=
    Matrix.ext fun _ _ => sun_send ..
  rw [Safe,e,op_inf,VolumeComparison.opNorm_none]
  exact Op.norm _

private lemma ore_action :
    LocalWeights.KernelBound B.z (ore B c) N (send B ∘ y) L (send B ∘ (M *ᵥ y))
      (B.ρ (L.prod N) (vec M) * op (.fin c) M ^ (1 : ℝ)) := by
  rw [Real.rpow_one, op, F_ore B]
  exact ⟨M.map (send B),_,_,le_rfl,fun i j =>
    Place.le_abvMax (ore B c).place (Set.finite_range (send B ∘ vec M)) (i,j),
    (funext ((send B).map_mulVec M y)).symm, rfl⟩

end

def ray (P : LocalPrice B.z (some (sun B a)) 1) : Slip K :=
  fun j => P.ρ j.layout (send B ∘ j.val)

def dust (P : LocalWeights.CoefficientWeight B.z (ore B c)) : Slip K :=
  fun j => P.ρ j.layout (send B ∘ j.val)

omit [NumberField K] in
lemma ray_val (P) [Finite X] [Nonempty X] (L : Layout Plane X) (x) :
    (ray B a P).ρ L x = P.ρ L (send B ∘ x) := rfl

lemma dust_val (P) [Finite X] [Nonempty X] (L : Layout Plane X) (x) :
    (dust B c P).ρ L x = P.ρ L (send B ∘ x) := rfl

/-- Quote sets for the harvest. -/
def localPriceSpace (v : Place K) : Set (Slip K) :=
  match v with
  | .inf a => ray B a '' {P | P.TriangleBound}
  | .fin c => dust B c '' {P | P.HasTriangleBound}

lemma compact_stockpile (v : Place K) : IsCompact (localPriceSpace B v) := by
  cases v with
  | inf a =>
    exact (LocalPrice.isClosed_triangleBound ..).isCompact.image
      ((Slip.continuous_iff _).mpr fun _ _ => LocalPrice.continuous_ρ ..)
  | fin c =>
    exact (LocalWeights.CoefficientWeight.isClosed_hasTriangleBound ..).isCompact.image
      ((Slip.continuous_iff _).mpr fun _ _ => LocalWeights.CoefficientWeight.continuous_ρ ..)

private lemma valid_stockpile (v : Place K) :
    ∀ q ∈ localPriceSpace B v, Quote B v 1 q := by
  cases v with
  | inf a =>
    rintro _ ⟨P, hP, rfl⟩
    exact {
      nn _ _ := P.nn ..
      zero _ := by rw [ray_val,send_zero,P.zero]
      prod L _ x := by simpa [ray_val,comp_tpi] using P.prod L (fun i => send B ∘ x i)
      inheritOp _ _ _ _ _ _ := P.pay (sun_action ..)
      adds s _ _ _ _ _ L hL x := by
        have hw := span_pos zero_lt_one s
        simp only [ray_val,comp_sum]
        exact (hP hw le_rfl hL).sum hw _
      upper L x := by
        rw [cap, F_sun B]
        exact P.upper ..
    }
  | fin c =>
    rintro _ ⟨P, hP, rfl⟩
    exact {
      nn _ _ := P.nn ..
      zero _ := by rw [dust_val,send_zero,P.zero]
      prod L _ x := by simpa [dust_val,comp_tpi] using P.prod L (fun i => send B ∘ x i)
      inheritOp _ _ _ _ _ _ := P.pay (ore_action ..)
      adds s _ _ _ _ _ L hL x := by
        have hw := span_pos zero_lt_one s
        simp only [dust_val,comp_sum]
        exact (hP hw (le_add_of_nonneg_right zero_le_one) hL).sum hw _
      upper L x := by
        rw [cap, F_ore B, Real.rpow_one]
        exact P.upper ..
    }

private lemma stable_stockpile (v : Place K) :
    ∀ q ∈ localPriceSpace B v, ∀ z, q.shift z ∈ localPriceSpace B v := by
  cases v with
  | inf a =>
    rintro _ ⟨P, hP, rfl⟩ z
    exact ⟨_,LocalPrice.TriangleBound.shift hP (stable B) z,
      Slip.agree (fun _ _ => P.shift_ρ ..)⟩
  | fin c =>
    rintro _ ⟨P, hP, rfl⟩ z
    exact ⟨_,LocalWeights.CoefficientWeight.HasTriangleBound.shift hP (stable B) z,
      Slip.agree (fun _ _ => P.shift_ρ ..)⟩

theorem pile (v : Place K) : PriceSubfamily B v 1 (localPriceSpace B v) where
  temp := zero_lt_one
  valid := valid_stockpile B v _
  stable := stable_stockpile B v _
  trades _ _ _ L {x} hx := by
    obtain ⟨s,hL,pos⟩ := wide B L
    have hx' := comp_nonzero (send B) hx
    cases v with
    | inf a =>
      have hw : 1 ≤ B.z.overhead s + 1 := le_add_of_nonneg_left pos.le
      obtain ⟨P, hp, hg⟩ := exists_price B.z (some (sun B a)) zero_lt_one hw L hx'
      refine ⟨ray B a P, ⟨P,P.sharpen B.tight (zero_lt_one.trans_le hw) hp,rfl⟩,
        fun r b h => ?_⟩
      filter_upwards [hg.split hL pos h] with n hn
      obtain ⟨y,ch,co⟩ := hn
      obtain ⟨z,e⟩ := feed B (tpow (send B ∘ x) n - y)
      exact ⟨z,by rwa [← cold_send,e],by rwa [F_sun B,send_error,e,sub_sub_cancel]⟩
    | fin c =>
      obtain ⟨P,hp,hg⟩ := LocalWeights.draw B.z (ore B c) pos L hx'
      refine ⟨dust B c P, ⟨P,P.sharpen B.tight pos hp,rfl⟩,fun r b h => ?_⟩
      rw [mul_one] at h
      filter_upwards [hg _ h] with n hn
      rw [mul_add] at hn
      obtain ⟨y,co,ch⟩ := LocalWeights.extract_low ((L.supp_pow n).trans hL) pos hn
      obtain ⟨z,rfl⟩ := feed B y
      refine ⟨z,ch,?_⟩
      rw [F_ore B,send_error]
      exact Place.abvMax_le _ (Real.exp_pos _).le co

theorem market (v : Place K) {t : ℝ} (ht : 0 < t) : Market B v t :=
  ((pile B v).temper ht).market

theorem envelope_holds : Envelope where
  law B v _ ht := market B v ht

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests
