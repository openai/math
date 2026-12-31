module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Boot.Fuel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bakery
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Have
import OAI.NumberTheory.Langlands.GaloisReciprocity.Budget
import OAI.Analysis.Langlands.Energy.Control

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Boot

open Analysis.Langlands

/-!
# Station supply

At all large scales we can choose a fuelled station, with costs
independent of the scale. Use the stem at a registry label-field
Artin stage for motions and winding; its energy bill is uniformly
moderate even though labels change.
-/

open FundamentalCurve Pitch Fwd Fwd.E LieQuotient _root_.Filter _root_.NumberField

/-- Interface for price of pitch pixels. -/
def Sticker : Prop :=
  ∀ {K : Sky} (px : Pixel K) {α : Type} {label : K.Z → α} {L C},
    Energy.MeshBudget K.energy label L C →
    ∀ (S : Scale), 1 ≤ S.M →
    ∀ t : Finset ℝ, t.card ≤ Real.exp (S.M^250) →
    (∀ z w, label z = label w → Together t z.1.toAdd w.1.toAdd → px.tag z = px.tag w) →
    ∀ {r}, C * (L + S.M^250 + 1) ≤ r → px.Budget S r

theorem pins_count (m : ℕ) (hm : (5:ℝ) ≤ m) :
    (pins m).card ≤ Real.exp ((m:ℝ)^250) := by
  refine (Nat.cast_le.mpr (card_pins m)).trans ?_
  push_cast
  apply le_trans _ (Real.add_one_le_exp _)
  suffices 2*(m:ℝ)^80 + 2 ≤ (m:ℝ)^250 by linarith
  have h : (1:ℝ) ≤ m := by linarith
  refine le_trans (b := (m:ℝ)^81) ?_ (pow_le_pow_right₀ h (by norm_num))
  rw [pow_succ]
  nlinarith [one_le_pow₀ (n := 80) h]

theorem logRD (F : GField) : PNT.logRD F = Real.log (rootDiscr F) := by
  have := discr_ne_zero F
  rw [rootDiscr_def, Real.log_rpow (by positivity), PNT.logRD, div_eq_mul_inv,
    mul_comm, Int.cast_abs]

theorem sticker_cost {x c m : ℝ} (hc : 0 ≤ c) (hm : 1 ≤ m) (hc' : 3*c ≤ m)
    (hx : x ≤ m^110) :
    c * (x + m^250 + 1) ≤ m^255 := by
  have h : x ≤ m^250 := hx.trans (pow_le_pow_right₀ hm (by norm_num))
  have hm' := one_le_pow₀ (n := 250) hm
  calc
    _ ≤ c * (3*m^250) := mul_le_mul_of_nonneg_left (by linarith) hc
    _ = m^250 * (3*c) := by ring
    _ ≤ m^251 := by rw [pow_succ m 250]; gcongr
    _ ≤ _ := pow_le_pow_right₀ hm (by norm_num)

theorem sticker_budget (sticker : Sticker) {B : Base} {T : Tower B} {e}
    (he : StageBudget (⊥ : LieQuotient T.K) e) (F : GField) (c : Backdrop T)
    (h : artin T.K F ≤ c.q) (m : ℕ) (hm : (5:ℝ) ≤ m) (he' : 3*e ≤ m)
    (hd : Real.log (rootDiscr F) ≤ (m:ℝ)^110) :
    (mesh m (K := c.sky) (toArtin h)).Budget ⟨m⟩ ((m:ℝ)^255) := by
  have hm' : (1:ℝ) ≤ m := by linarith
  have mp : 0 < m := by exact_mod_cast zero_lt_one.trans_le hm'
  have b := (he.artin c bot_le F h).budget (Energy.Control.const ())
  refine sticker _ b _ hm' _ (pins_count m hm) ?_ ?_
  · intro z w eq ht
    exact mesh_equal _ _ mp z w (congrArg Prod.snd eq) ht
  rw [zero_add, logRD]
  exact sticker_cost (zero_le_one.trans he.one_le) hm' he' hd

variable [PeriodRings] [HaveScene]

theorem backdrop {B : Base} [B.Valid] (T : Tower B) [T.Valid]
    (P : Seed) (R : P.Registry) (m : ℕ) :
    ∃ (c : Backdrop T) (h : artin T.K (P.F m) ≤ c.q), c.Valid ∧
      (∀ p ∈ P.sig.good, c.sky.good p) ∧
      ∀ p ∈ P.sig.good, IsConj (P.step m p) (toArtin h (c.sky.frob p)) := by
  let c := Backdrop.artin T (P.F m) (· ∈ P.sig.good)
  have : c.Genuine := by
    refine Backdrop.artin_genuine _ _ _ P.valid.cofin (fun p hp => ?_)
    rw [notMem_ramPrimes]
    rintro v rfl
    exact R.unram m v hp
  have h : artin T.K (P.F m) ≤ c.q := le_refl _
  refine ⟨c,h,inferInstance,fun _ => id, fun p hp => ?_⟩
  obtain ⟨v,rfl⟩ := FinPlace.p_surjective (K := P.F m) p
  exact (R.frob m v hp).trans (c.isConj_arFrob h v hp).symm

theorem quarry (sticker : Sticker) (u : Stem) (hu : u.Grows) (Q : Geo → Prop)
    (hq : ∀ (c : Backdrop u.T) [c.Valid] (s : u.Shoot c) (p : Pixel c.sky),
      p.FiniteSpan → Q (s.geo p) ∧ (s.geo p).Nesting)
    (P : Seed) (R : P.Registry) : Supply R Q := by
  let := hu.base
  let := hu.tower
  obtain ⟨e,he⟩ := stageBudget (⊥ : LieQuotient u.T.K)
  obtain ⟨d,hd,hr⟩ := hu.rim R.rep R.geometric R.effective ⊥
  refine ⟨d,e,hd,zero_lt_one.trans_le he.one_le,?_⟩
  filter_upwards [R.disc, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (5:ℝ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (3*e))] with m hd' hm he'
  have mp : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  obtain ⟨c,h,hv,hg,hf⟩ := backdrop u.T P R m
  obtain ⟨s⟩ := hu.shoot c
  obtain ⟨q,nest⟩ := hq c s (mesh m (toArtin h)) (span _ _)
  refine ⟨mine m P s.F u.C (toArtin h), rfl, q, ?_⟩
  exact mined m P s.F u.C _ R d e mp s.sound nest hu.climate hg hf
    (hr c s _ (toArtin_proj h)) (he.format c .low)
    (sticker_budget sticker he _ c h m hm he' hd')

end Boot
end OAI.NumberTheory.Langlands.GaloisReciprocity
