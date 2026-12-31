module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Pan.Slice
public import OAI.NumberTheory.Langlands.Reel
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Pan.Bake

/-!
# Slice reading gives an engine quote and the fare
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Pan.Slice

open Real Engine Pie Coil
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {a : S.QuakeShape} {M : Marks a}
    {p : Nat.Primes} {l : S.Scope p}
    {P : M.Pan} {b D : ℕ}

@[expose] def Bite (e : P.Slice b) (D : ℕ) (X : P.Inputs p) (Y : l.Plate a P.side)
    (K u t : ℝ) (i : M.Invoice b) (cost : P.Cut → ℝ) : Prop :=
  i.Small K (t*e.tax) ∧
    P.Taste D X Y (u * (K * (t * e.tax))) (t * (u * e.limit))
      i.song (i.cost u) (fun w => u * cost w)

@[expose] def Fog (P : M.Pan) (Y : l.Plate a P.side) (depth : ℝ) : Prop :=
  ∀ d ∈ Set.Ioc 0 depth, ∀ i, Vapor (P.dial i) Y.z d

variable {e : P.Slice b} {k : P.Kit b} {L B K u t : ℝ}
    {X : P.Inputs p} {Y : l.Plate a P.side}
    {i : M.Invoice b} {cost : P.Cut → ℝ}
    (hue : P.Hues)

local notation "q" => zoom p D
local notation "c" => boost b q
local notation "v" => e.control p D k hue u


private lemma payout (hq : Big b q) (hw : 0 < e.wage)
    (r : (v).Records) (hr : (v).reads r = P.tape i.song)
    (hp : ∀ w j, (r w).price j = c * i.cost u (P.mark w j))
    (hn : ∀ w, (r w).normalLoss = u * cost w) :
    e.width q * (v).wage q e.run t r = u * e.fare k q t i cost := by
  have score (s : M.Song b) : (v).index q (P.tape s) = k.score q s := by
    simp only [Control.index, control, Kit.score, Finset.mul_sum]
    exact Finset.sum_comm
  have ins : (v).insertion r = c * u * P.charge i.price := by
    simp only [Control.insertion, hp, Invoice.cost, charge, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun w _ => ?_))
    change (P.slab w).mass * _ = _
    ring
  have loss : (v).loss r = u * P.normal cost := by
    simp only [Control.loss, hn, normal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  have aim : (v).goal = P.tape e.aim := rfl
  have temp : (v).T = c / e.wage * (u * e.tax) := rfl
  rw [Control.wage, hr, aim, score, score, ins, loss, temp, fare, use, width]
  split
  · rw [unitWidth, ite_eq_left ‹_›]
    field_simp [hq.boost_pos.ne', hw.ne']
  · ring

/-- Eating a slice. Quote at bid multiplier `t`, exact-match flag,
fare identity and (under unary strict tip drop, special multiplier)
engine tip. -/
lemma Bite.eat (hb : e.Bite D X Y K u t i cost)
    (hl : l.Loom D) (hq : Big b q) (hg : P.Good p)
    (hL : 1 ≤ L) (hB : 1 ≤ B)
    (hk : k.Fits q L K) (he : e.Valid L B)
    (hu : 0 < u) (ht : 0 < t)
    (hv : Fog P Y (u * (K * (t * e.tax)))) :
    ∃ r, (∀ R, (v).Quote D K R e.run X t r) ∧
      (i.song = e.aim → (v).Exact e.run r) ∧
      e.width q * (v).wage q e.run t r = u * e.fare k q t i cost ∧
      (P.pair = false → 1/K ≤ k.tip e.aim - k.tip i.song →
        ∀ s, t = Rates.cap s ^ 2 → (v).Tip D K s X r) := by
  have hz := he.wage_pos hL
  have ha := zero_lt_one.trans_le hL
  have hm := zero_lt_one.trans_le hk.one
  have hp := hq.pos
  have hc := hq.boost_pos
  have hx := (inv_pos.mpr (zero_lt_one.trans_le hB)).trans_le he.tax.1
  have hr := zero_lt_one.trans_le (k.lever.one 0)
  have hbuf : 0 < k.buf q := by unfold Kit.buf buffer; positivity
  have temp : (v).T = c / e.wage * (u * e.tax) := rfl
  have heat : 0 < t*(v).T := by rw [temp]; positivity
  have margin : (v).margin q t = k.buf q * (t*(v).T) := rfl

  have depth {E : ℝ} (hE : 0 ≤ E) (eh : E * k.buf q * c * L ≤ K) :
      (v).margin q t * E ≤ u * (K * (t * e.tax)) := by
    rw [margin, temp, div_eq_mul_inv]
    calc
      _ = u * ((E * k.buf q * c * e.wage⁻¹) * (t*e.tax)) := by ring
      _ ≤ _ := by
        gcongr
        exact (mul_le_mul_of_nonneg_left
          ((inv_le_comm₀ hz ha).mpr he.wage.1) (by positivity)).trans eh
  have d := depth zero_le_one (by simpa using hk.depth)
  rw [mul_one] at d
  have mist := hv _ ⟨by rw [margin]; positivity, d⟩
  have low (w j E) (h : E = 1 ∨ E = 10 * exp (P.slab w).stop) :
      (E * q^P.dim * c) * i.cost u (P.mark w j) ≤ t * (v).T := by
    have heq : 0 < E ∧ E * q^P.dim * L ≤ K := by
      rcases h with rfl|rfl
      · exact ⟨zero_lt_one, hk.loss⟩
      · exact ⟨by positivity, hk.endLoss w⟩
    have hE := heq.left
    have guard : E * q ^ P.dim ≤ K / e.wage := (le_div_iff₀ hz).mpr
      ((mul_le_mul_of_nonneg_left he.wage.2 (by positivity)).trans heq.right)
    have cheap : i.price (P.mark w j) ≤ t * e.tax / K :=
      (le_div_iff₀ hm).mpr (by rw [mul_comm]; exact hb.1 _)
    rw [temp, Invoice.cost]
    calc
      _ ≤ (E * q^P.dim * c) * (u * (t*e.tax/K)) := by gcongr

      _ ≤ (K/e.wage*c) * (u * (t*e.tax/K)) := by gcongr
      _ = _ := by field_simp
  choose r hr using fun w => bake hl hq hg hb.2 mist hk.one hk.dim heat.le d w
    (depth (exp_pos _).le (hk.start w)) (low w)
  have read : (v).reads r = P.tape i.song := funext fun w => (hr w).read
  refine ⟨r, fun R => ⟨fun w => (hr w).window _ R, fun w => (hr w).audit _⟩, ?_,
    payout hue hq hz r read (fun w => (hr w).price) (fun w => (hr w).normal), ?_⟩
  · intro good _
    rw [read, good]
    rfl
  intro h g s hs
  subst t
  refine ⟨fun w => (hr w).window 1 1,
    fun w => ((hr w).audit true).unary h,
    fun w => ((hr w).audit true).loss rfl, ?_⟩
  have initial (s : M.Song b) : (v).initial (P.tape s) = k.tip s := by
    unfold Control.initial Kit.tip
    congr 1
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  change _ ≤ (v).initial (P.tape e.aim) - _
  rwa [read, initial, initial]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Pan.Slice
