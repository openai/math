module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Stair
public import OAI.NumberTheory.Langlands.LatticeModifications.PriceLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Feedback
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayCompose
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Big
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Signature price theorem
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive

open Analysis.Langlands CategoryTheory.Langlands
open Rates Filter FieldSetup Scope Real

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes}

variable {m : Micro} {k : Fin m.trunc} {c : Chip}

/-- Nominal Gaussian worker-pair mass. -/
private lemma mass (h : BrashM m) :
    (pair k c).target ∈ Set.Icc (0.99 * m.tail^2) (m.tail^2) := by
  rw [Stock.target,leaves,m.leafTail_eq_normal,m.tail_eq_leading,
    add_zero, sq m.peak, mul_div_cancel_right₀ _ m.peak_pos.ne']
  have hup := Normal.tail_le_leading m.peak_pos
  have hlo := Normal.leading_le_tail_mul m.peak_pos
  have ht : 0 < Normal.tail m.peak := by
    have := m.leafTail_pos 0
    rwa [m.leafTail_eq_normal,add_zero,sq m.peak,
      mul_div_cancel_right₀ _ m.peak_pos.ne'] at this
  constructor
  · calc
      _ ≤ 0.99 * (Normal.tail m.peak * (1 + (m.peak ^ 2)⁻¹)) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Normal.leading_pos m.peak_pos).le hlo _) (by norm_num)
      _ ≤ 0.99 * (Normal.tail m.peak * (1 + 0.001)) ^ 2 := by
        gcongr
        growth unfold [Micro.peak,Micro.nu] [h]
      _ ≤ _ := by nlinarith only [sq_nonneg (Normal.tail m.peak)]
  · exact pow_le_pow_left₀ ht.le hup _

variable [GenericKit.{0}] {K : LabelKit} {A : RateAtlas K} {f : Fleet A p}
  {ls : Bool → S.Scope p} {a : S.QuakeShape} {o : Bool} {i : S.Leg}
  {T : S.clock.Color}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox A p C}

def take (k : Fin m.trunc) (c : Chip) (song : ∀ j, S.chassis.Songs p m j) :
    (pair k c).Songs S.chassis p := fun _ => song _

private lemma deliver [SemTensor C]
    {I : Type} [Fintype I] {song : I → (∀ j, S.chassis.Songs p m j)}
    {u mass tol : ℝ} {lo hi}
    (pay : Pays u (fun j => (pair k c).ticket D u (take k c (song j))) mass lo hi tol)
    (score : I → ℝ) :
    Pays u (fun j => genRed u (D.chip c (bits k.val) (song j) (score j))) mass lo hi tol := by
  let req (w : (pair k c).Leaf → m.Leaf) :=
    Pays u (fun j => genRed u (D.weave.weave (.pack _)
      (fun z => D.leaf c (song j (w z)) (m.fee (score j) (w z))))) mass lo hi tol
  change req (fun z => z.val)
  have e : (fun z => some ((pair k c).worker z)) = (fun z => z.val) := by
    funext ⟨l,hl⟩
    cases l with
    | some => rfl
    | none => simp [bits] at hl
  rw [← e]
  exact pay

variable {s γ t u : ℝ}

lemma testable {l : S.Scope p} {o : Bool} {q : l.Quake} {y : q.Site o}
    (i : S.Leg) (k : Fin m.trunc) (h : D.OnAir S.chassis c m)
    (hs : Sings y T s) (hb : body s ≤ m.coarse) :
    (hire k c i).Testable D (body s) (take k c (y.songs T m)) := by
  constructor
  · intro z
    apply h.taut
    intro r
    exact ⟨(hs _ _ _).1,(hs _ _ _).2.mono hb⟩
  · intro z
    exact hs _ _ _

private lemma serve
    {J n d r w}
    (pitch : OnPitch ls a o i T J n d r γ s u w)
    (h : Heat S k c s γ t u)
    (week : f.HeatWeek S.chassis s)
    (feedback : ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox A p C},
      f.has D → D.OnAir S.chassis c m)
    (hm : BrashM m)
    (fit : (kiosk k c A f.tuner i s).Fits)
    (hb : body s ≤ m.coarse) :
    Charges f ls a o T J n d r k.val c m u := by
  intro C _ _ _ _ _ _ _ D hd I _ x tag y hy
  have test (j) := testable i k (feedback hd) (pitch.sings (x j) (hy j)) hb
  let song (j) := (y j).songs T m
  have allows (j) :
      (plan S k c t u).Allows m s u u (swatches S k c w)
        ((hire k c i).film (take k c (song j)))
        (if x j then 0 else u) (if x j then u/2 else u) := by
    apply h.allows
    intro packet
    exact pitch.bill (x j) (hy j) (j := packet.val.val)
      ⟨(m.recut_bounds packet.val.property).1, packet.property⟩
  let lo (j) := if x j then 0 else u
  let hi (j) := if x j then u/2 else u
  have pay : Pays u (fun j => (pair k c).ticket D u (take k c (song j)))
      (pair k c).target lo hi ((pair k c).toll (u+u)) := by
    refine week.price (D := D) hd (q := kiosk k c A f.tuner i s) fit
      (u := u) (H := u) (P := plan S k c t u) (F := swatches S k c w)
      (x := fun j => take k c (song j)) (lo := lo) (hi := hi) h.pos
      (div_le_self h.pos.le (le_trans (by norm_num) h.cap))
      h.plan_fits test ?_
    intro j
    apply Setup.rehearses _ _ h.pos.le
    · exact (test j).2
    · exact allows j
  have cost : (pair k c).toll (u+u) ≤ m.tail^2 * super m * (2*u) := by
    rw [two_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mass hm).2 (super_pos m).le)
      (add_nonneg h.pos.le h.pos.le)
  exact deliver (k := k) (c := c) (song := song) (pay.mono (Stock.target_pos _).le (mass hm).1 le_rfl le_rfl cost)

omit [GenericKit] in
private lemma micro (s : ℝ) (hs : 1 < s) (k : ℕ) :
    ∀ᶠ m in comap Micro.M atTop,
      k < m.trunc ∧ Budget m s ∧ body s ≤ m.coarse ∧ 2 ≤ m.lg ^ 10 ∧ BrashM m := by
  have hm : Tendsto Micro.M (comap Micro.M atTop) atTop := tendsto_comap
  have lg := tendsto_log_atTop.comp hm
  have tr : Tendsto Micro.trunc (comap Micro.M atTop) atTop := by
    apply tendsto_atTop_mono (fun _ => Nat.le_succ _)
    exact tendsto_nat_floor_atTop.comp (tendsto_log_atTop.comp (tendsto_log_atTop.comp lg))
  filter_upwards [tr.eventually (eventually_gt_atTop k),
    tr.eventually (eventually_ge_atTop ⌈s^2⌉₊),
    hm.eventually (eventually_ge_atTop (body s)), brashM]
    with m hk hm' hb h
  refine ⟨hk,⟨hs, (Nat.le_ceil _).trans (by exact_mod_cast hm')⟩, hb.trans ?_, ?_, h⟩
  · growth unfold [Micro.coarse,Micro.bandwidth] [h]
  · growth [h]

omit [GenericKit] in
private lemma large (W θ : ℝ) :
    ∀ᶠ s in atTop,
      1 < s ∧ 2 ≤ cap s ∧ 2 * W ≤ cap s ∧
      θ ≤ cap s ∧ 3/2 * θ < pot s 0.010 := by
  simp only [eventually_and]
  refine ⟨eventually_gt_atTop 1,?_,?_,?_,?_⟩
  all_goals
    apply Growth.atTopReal
    intro U _ hs
    growth unfold [cap,pot] [hs]

theorem payLaw
    (raw : Raw)
    (roof : S.RoofLaws)
    (kin : ∀ l : S.Scope p, l.Kinematics)
    (ht : ∀ l : S.Scope p, l.HeightLaws)
    (price : f.PriceLaw)
    (feedback : f.Feedback) :
    Fee f S := by
  intro ls a o i T clash J hJ n d hd r hr k c
  obtain ⟨γ,hγ,plates⟩ := pitch raw (fun x => kin _) (fun x => ht _) roof clash hJ n hd hr
  let W := ration S k c
  have hW : 0 < W := ration_pos ..
  let θ := 2 / (W * γ)
  have hθ : 0 < θ := by unfold θ; positivity
  obtain ⟨s,⟨s1,s2,sW,sθ,sD⟩,week,ready⟩ :=
    ((large W θ).and ((price.heat S.chassis).and plates)).exists
  obtain ⟨δ,hδ,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ready
  refine ⟨δ,hδ,?_⟩
  filter_upwards [micro s s1 k, feedback S.chassis c] with m hm on
  obtain ⟨hk,budget,hb,hsize,brash⟩ := hm
  intro u hu
  obtain ⟨w,pitch⟩ := h hu
  have z : Heat S ⟨k,hk⟩ c s γ (θ*u) u := by
    refine ⟨hu.1,s2,mul_pos hθ hu.1, mul_le_mul_of_nonneg_right sθ hu.1.le,?_,?_⟩
    · rwa [← mul_assoc,depth,mul_lt_mul_iff_left₀ hu.1]
    · change W * (γ * (2/(W*γ) * u)) = _
      field_simp
  intro C _ _ _ _ _ _ _ D hd
  exact serve pitch z week (@on) brash (fits _ _ _ _ i budget s2 sW hsize) hb D hd

end OAI.NumberTheory.Langlands.LatticeModifications.Hive
