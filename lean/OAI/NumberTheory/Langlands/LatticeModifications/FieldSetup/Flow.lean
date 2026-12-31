module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.RepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coach
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.ColorFlow
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Factors
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Cog

/-!
# Uniform continuity in the clock, on bounded color sets
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open MGL Matrix Period
open scoped Matrix.Norms.Operator

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

local notation "St" => S.Leg → Step S.n S.Emb

def skew (step : St) (d : S.Dial) : ∀ b, GL (S.Idx b) ℝ
  | none =>
    (S.infinityW (MGL.split _ _ (.ofAdd (d.bias step))) * swell _ (.ofAdd d.mainScale))⁻¹
  | some i => (swell _ (.ofAdd (d.auxR i)))⁻¹

lemma ct_skew (step : St) (v b) :
    Continuous fun x => S.skew step (S.dial x v) b := by
  have h := continuous_swell (ι := S.Idx b) |>.comp
    (continuous_ofAdd.comp (S.continuous_scale v b))
  cases b
  · exact ((S.continuous_infinityW.comp (MGL.continuous_split.comp
      (continuous_ofAdd.comp (S.continuous_bias v step)))).mul h).inv
  · exact h.inv
def wear (step : St) (d e : S.Dial) (b : Option S.clock.Aux) : ℝ :=
  ‖(S.skew step e b * (S.skew step d b)⁻¹).val - 1‖

lemma ct_wear (step : St) (v b) :
    Continuous fun x : S.clock.Color × S.clock.Color =>
      S.wear step (S.dial x.1 v) (S.dial x.2 v) b := by
  have h := S.ct_skew step v b
  exact ((Units.continuous_val.comp ((h.comp continuous_snd).mul
    (h.comp continuous_fst).inv)).sub continuous_const).norm

lemma ct_bill (v b) :
    Continuous fun x : S.clock.Color × S.clock.Color =>
      bill (S.dial x.1 v) (S.dial x.2 v) id b := by
  have di {f : S.clock.Color → ℝ} (h : Continuous f) :
      Continuous fun x : S.clock.Color × S.clock.Color => |f x.1 - f x.2| :=
    ((h.comp continuous_fst).sub (h.comp continuous_snd)).abs
  exact (continuous_finsetSum _ (fun _ _ =>
    ((S.continuous_mult ..).comp continuous_fst).mul (di (S.continuous_time ..)))).add
    (continuous_const.mul ((di (S.continuous_base _)).add
      (continuous_finsetSum _ fun _ _ => di (S.continuous_jump ..))))



def mild (ε : ℝ) (step : St) (d e : S.Dial) (b : Option S.clock.Aux) : Prop :=
  S.wear step d e b < ε ∧ S.wear step e d b < ε ∧
  (2 * Fintype.card (S.Idx b)) * bill d e id b < ε

lemma open_mild (ε : ℝ) :
    IsOpen {x : S.clock.Color × S.clock.Color |
      ∀ v step b, S.mild ε step (S.dial x.1 v) (S.dial x.2 v) b} := by
  have := S.finite_steps
  simp_rw [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun step =>
    isOpen_iInter_of_finite fun b => ?_
  have h := S.ct_wear step v b
  exact (isOpen_lt h continuous_const).inter
    ((isOpen_lt (h.comp continuous_swap) continuous_const).inter
      (isOpen_lt (continuous_const.mul (S.ct_bill ..)) continuous_const))

lemma mild_refl {ε : ℝ} (he : 0 < ε) (step : St) (d b) :
    S.mild ε step d d b := by simp [mild,wear,bill,he]


variable {S}
namespace Scope.Plate

variable {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape} {s : Bool}
  (X : l.Plate a s)

lemma split_factor (b) :
    ∃ C, ∀ d, (X.traj d b).Λ.real = S.skew a.step d b * C := by
  cases b with
  | some i =>
    refine ⟨1,fun d => ?_⟩
    rw [mul_one]
    exact aux_real d i
  | none =>
    let c := -(logDet X.h).toAdd + Digit.logP p * X.degree
    let g := MGL.split _ _ (.ofAdd c) * X.h
    refine ⟨(S.infinityW g)⁻¹,fun d => ?_⟩
    have e : X.adjusted d = g * MGL.split _ _ (.ofAdd (d.bias a.step)) := by
      change MGL.split _ _ (.ofAdd c * _) * _ = _
      erw [map_mul,mul_assoc,(split_commute _ X.h).eq, ← mul_assoc]
      rfl
    change (X.mainΛ d).real = _
    rw [main_real,e,map_mul,swell_comm,mul_assoc,_root_.mul_inv_rev]
    rfl

lemma trans_factor (d e b j) :
    (X.path d b j).Λ.trans (X.path e b j).Λ 1 =
      S.skew a.step e b * (S.skew a.step d b)⁻¹ := by
  obtain ⟨C,h⟩ := X.split_factor b
  rw [Period.trans,map_one,mul_one]
  change (X.traj e b).Λ.real * (X.traj d b).Λ.real⁻¹ = _
  rw [h,h,_root_.mul_inv_rev,mul_assoc,mul_inv_cancel_left]


variable [HaveBridge] [HaveRep]

lemma change_mild {ε d e b} (hm : S.mild ε a.step d e b) (hx : X.Realized)
    (h : d.power = e.power) (j) :
    (X.path d b j).Change (X.path e b j) ε := by
  constructor
  · funext q _
    let qi : Nat.Primes := ⟨q, Fact.out⟩
    cases b with
    | some i => exact (aux_fin ..).trans (aux_fin ..).symm
    | none => exact (X.main_fin d qi).trans (X.main_fin e qi).symm
  · rw [trans_factor]
    exact hm.1.le
  · rw [trans_factor]
    exact hm.2.1.le
  · obtain ⟨_,hb,hf⟩ := fare d e hx b j h
    exact Fare.strip (X.step_path ..) (X.step_path ..) hb hf hm.2.2.le

public lemma flow (l : S.Scope p) (B : ℝ) {ε} (he : 0 < ε) :
    ∃ δ > 0,
    ∀ {a s} {X : l.Plate a s} (_ : X.Realized) (v) {t t' : S.clock.Color}
      (_ : ‖t‖ ≤ B) (_ : dist t t' < δ) (b j),
        (X.path (S.dial t v) b j).Change (X.path (S.dial t' v) b j) ε := by
  have hc := (isCompact_closedBall (0 : S.clock.Color) B).image
    (continuous_id.prodMk continuous_id)
  obtain ⟨δ,hd,h⟩ := hc.exists_cthickening_subset_open (S.open_mild ε) (by
    rintro _ ⟨x,_,rfl⟩
    exact fun _ _ _ => S.mild_refl he ..)

  refine ⟨δ,hd,?_⟩
  intro a s X hx v t t' ht hg b j
  refine X.change_mild (h (Metric.mem_cthickening_of_dist_le (t,t') (t,t) _ _
    ⟨t,by simpa,rfl⟩ ?_) v a.step b) hx (S.power_eq ..) _
  rw [dist_comm,Prod.dist_eq]
  exact max_le (by simpa using hd.le) hg.le

end Scope.Plate
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

