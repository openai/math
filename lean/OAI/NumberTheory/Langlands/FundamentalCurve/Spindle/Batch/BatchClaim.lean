module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Batch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Damages

/-!
# Horizontal comparison with independent designations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
open scoped NNReal
open Damages

variable {X : C} {l : Sleeve S X} {H : S.Horizons} {x : M.Probe l.s.slot}

namespace Batch
variable (b : Batch l H x) (c : Ad H l.s x)

abbrev tray (l : Sleeve S X) := ∀ i, l.F.Cell i

abbrev clear (u : tray l) := ∀ i, l.s.reg (u i).val

abbrev fixed (c : Ad H l.s x) : Batch l H x := ⟨fun _ => c⟩

def loss (U V W Z : tray l) (m : ℝ≥0) (p P : ℝ) (i) :=
  let j := jaws (U i) (V i) m
  (b.shop i).obj j p (W i) - (l.priceV i (M.square x)).call j p - P * rdist (W i) (Z i)

variable {U V W Z : tray l}

lemma switch_one (v : l.Lined)
    (hu : clear U) (hv : clear V) (hw : b.Accepts W) (hz : clear Z)
    (m : ℝ≥0) (p : ℝ) {P : ℝ} (hp : 0 ≤ P) {ε : ℝ} (he : 0 < ε) :
    ∃ Y, (fixed c).Accepts Y ∧ ∀ i,
      b.loss U V W Z m p P i ≤ (fixed c).loss U V Y Z m p P i + ε := by
  let K (i) (u : l.F.Cell i) := l.s.reg u.val
  have uses i : (jaws (U i) (V i) m).Uses (K i) := by simp [jaws,K,hu i,hv i]
  have same i (J : CutTilt (l.F.Cell i)) (hJ : J.Uses (K i)) (t) :
      (b.shop i).call J t = ((fixed c).shop i).call J t := by
    rw [shop,shop,Sleeve.priceH,Sleeve.priceH,Office.call_shift,Office.call_shift]
    exact (b.ad i).pressure v.board c (v.lo i) (v.hi i) _ J hJ _
  choose Y hy g using fun i => exchange _ _ (live _ (b.good v i).toIsRaw)
    (live _ ((fixed c).good v i).toIsRaw) (K i) (same i) (uses i) p (hz i) hp (hw i) he
  refine ⟨Y,hy,fun i => ?_⟩
  unfold loss
  linear_combination g i

lemma switch (v : l.Lined)
    (hu : clear U) (hv : clear V) (hw : b.Accepts W) (hz : clear Z)
    (m : ℝ≥0) (p : ℝ) {P : ℝ} (hp : 0 ≤ P) {A : ℝ}
    (h : ∀ Y, (fixed c).Accepts Y → ∑ i, (fixed c).loss U V Y Z m p P i ≤ A) :
    ∑ i, b.loss U V W Z m p P i ≤ A := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨δ,hd,hδ⟩ := exists_pos_mul_lt he (l.n : ℝ)
  obtain ⟨Y,y,g⟩ := b.switch_one c v hu hv hw hz m p hp hd
  refine (Finset.sum_le_sum (fun i _ => g i)).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (h Y y) (by simpa using hδ.le)

def discount (a B T : ℝ) (m : ℝ≥0) (p) := T + reach m p + a*B

def points (x : M.Probe l.s.slot) (U V : tray l) :=
  ∑ i, ((l.priceV i (M.square x)).d (U i) + (l.priceV i (M.square x)).d (V i))

variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
variable (v : l.Lined)
open Pin

lemma core (g : (c.room v.sheet).HC l.F (M.square x))
    (hu : clear U) (hv : clear V) (hw : (fixed c).Accepts W) (hz : clear Z)
    {B T : ℝ} (hb : 0 < B) (ht : 0 < T) (m : ℝ≥0) (p : ℝ) :
    ∑ i, (fixed c).loss U V W Z m p (discount M.a B T m p) i ≤
      budget M.a B T (l.tension (M.square x)).toReal (l.due x x)
        (len C X) (points x U V) m p := by
  refine le_trans ?_ (waste (v.owe c x) M.a_pos hb ht)
  let t : Fin 2 → ℝ := fun _ => m
  let K i : Fin 2 → l.F.Cell i := ![U i,V i]
  have h := g B T hb ht W Z hw hz (fun _ => p) t (fun _ => m.prop) K (by
    intro i j; fin_cases j; exact hu i; exact hv i)
  let b := (c.room v.sheet).bench l.F (M.square x)
  let R i := ∑ j, t j * (b i).v (K i j)
  have points' : ∑ i, R i = m * points x U V := by
    rw [points,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold R; rw [mul_add,Fin.sum_univ_two]; rfl
  have fee (i) : (fixed c).loss U V W Z m p (discount M.a B T m p) i =
      (b i).gain t (K i) p (W i) - discount M.a B T m p * rdist (W i) (Z i) :=
    congrArg (· - _) (gain_jaw (b i) ((fixed c).shop i) (l.priceV i (M.square x))
      rfl rfl (fun z hz => (v.extendsV c i z hz).2) m (U i) (V i) p (W i)).symm
  simp only [fee, Finset.sum_sub_distrib]
  have cost : rangeCost p t = reach m p := by simp [rangeCost, t, reach, two_mul]
  simp only [cost] at h
  rw [Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.sum_mul,
    FlagChain.sum_mass,points',← add_assoc] at h
  refine sub_le_iff_le_add.mpr (h.trans_eq ?_)
  rw [add_right_comm,budget,← Sb.rk_top]
  rfl

lemma claim (h : l.Thick) (pin : H.Pinned Booth.laws) (cmp : Pin.ComparisonTheorem)
    (hu : clear U) (hv : clear V) (hw : b.Accepts W) (hz : clear Z)
    {B T : ℝ} (hb : 0 < B) (ht : 0 < T) (m : ℝ≥0) (p : ℝ) :
    ∑ i, b.loss U V W Z m p (discount M.a B T m p) i ≤
      budget M.a B T (l.tension (M.square x)).toReal (l.due x x)
        (len C X) (points x U V) m p := by
  refine b.switch (advertise H l.s x) h.toLined hu hv hw hz m p
    (add_nonneg (add_nonneg ht.le (reach_nonneg m p)) (mul_nonneg M.a_pos.le hb.le))
    (fun _ y => core _ h.toLined (h.compare pin cmp _).2 hu hv y hz hb ht m p)

end Batch

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
