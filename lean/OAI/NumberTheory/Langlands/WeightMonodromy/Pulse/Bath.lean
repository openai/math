module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Voucher
public import OAI.NumberTheory.Langlands.WeightMonodromy.Step
import OAI.NumberTheory.Langlands.EN.CapBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Basic
import OAI.NumberTheory.Langlands.BandMeasure

/-!
# Scalar baths and fresh ramps

Reading a bath (tap at H on a number modulo some digits) allows
reading any function of those digits at a test bounded by H.

A state reading a ramp on fresh digits must pay for it; indeed,
at low enough positive scale the contracted ramp test factors
through those digits. Thus even just longitude is consumed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN MT NumberField ArithmeticIntersections Lab Real

abbrev word (K : GField) (p : Nat.Primes) (n : ℕ) := labOf (Word K p n)

variable {G : Geo finiteKit} {X Y : L} {A C : AL} {x : State G X}
  {p : Nat.Primes} {n m : ℕ} {H δ : ℝ} {K : GField}

lemma cost_gate (e : Gate X Y) (x : State G X) :
    cost δ (push e x) = cost δ x := by rw [cost,lon_push,dist_push_zero]; rfl

lemma cost_prod (x : State G X) (y : State G Y) :
    cost δ (x ⊗ₑ y) = cost δ x + cost δ y := by
  simp only [cost,lon_tens,dist_tens_zero_sq]
  ring

lemma cost_origin : cost δ (0 : State G X) = 0 := by simp [cost]

lemma low_anchor_all (G : Geo finiteKit) (X : L) (t) :
    LowAll (anchor G X t) t := fun _ _ => emit_anchor _ _ _ le_rfl

lemma low_origin : LowAll (0 : State G X) 0 := by
  rw [← anchor_zero]
  exact low_anchor_all _ _ _

lemma post_fiber [Gear] [Control G] {f : X → A} {g : X → C}
    (h : Sees (Em.c G A H) x f) (fiber : ∀ a b, f a = f b → g a = g b) :
    Sees (Em.c G C H) x g := by
  have k : g.FactorsThrough f := fun _ _ => fiber _ _
  obtain ⟨d,rfl⟩ := (Function.factorsThrough_iff _).mp k
  exact Gear.post d h

lemma post_echo [Gear] [Control G] [Echo.API G]
    {R : Type} [AddCommGroup R] {P : Echo G R} {f : X → A} {g : X → R}
    (h : Sees (Em.c G A H) x f) (b : P.Bound H)
    (fiber : ∀ a c, f a = f c → g a = g c) :
    P.Reads x g := by
  have e := P.display_rep
  rw [← e.eqn,Echo.reads_test]
  have tap : Sees (Em.c G (labOf P.display.carrier) H) x (P.display.map ∘ g) :=
    post_fiber h (fun a c i => congrArg P.display.map (fiber a c i))
  exact fun _ => tap.mono ((e.details.bound_iff b.1).mp b)

namespace Bath

variable {u : X → 𝓞 K}

lemma shorten [Gear] [Control G] (h : Bath p n H x u) (hm : m ≤ n) :
    Bath p m H x u :=
  post_fiber h (fun a b e => by
    rw [Function.comp_apply, Function.comp_apply, ← shorten_red hm, ← shorten_red hm]
    exact congrArg (Pulse.shorten hm) e)

lemma depth {B : Bank} {x : State B.geo X} (h : Bath p n H x u) :
    (Pulse.depth B K p n H).Reads x u :=
  Echo.reads_test.mpr (fun _ => h)

lemma extract [FiniteAPI G] {z : State G (X.prod Y)} {v : Y → 𝓞 K}
    (h : Bath p n H z (fun a => u a.1 + v a.2)) (lo : LowAll z 0) :
    Bath p n H (grade z).2 v := by
  rw [Bath,sees_iff]
  refine le_antisymm ((miss_snd_add _ lo (red K p n ∘ u) _).trans_eq ?_) (miss_nonneg ..)
  simpa only [Function.comp_def,map_add] using h.zero

end Bath

lemma cap_word {W : Web} [FineWeb W] (i) (hH : 0 ≤ H) :
    cap W.δ (Em.c (W.B i).geo (word K W.p n) H) = bill W K H n := by
  have e : (depth (W.B i) K W.p n H).Rep (redAdd K W.p n) (Em.c _ _ H) :=
    Echo.rep_tap (red_surj K W.p n) hH
  exact (e.cap_eq _).trans (depth_bill _ hH)

lemma pay_bath [Gear] {W : Web} [FineWeb W] {i}
    (hH : 0 ≤ H) (n : ℕ) {x : State (W.B i).geo X} (lo : LowAll x 0) (u : X → 𝓞 K) :
    ∃ y, Maintains y x ∧ Bath W.p n H y u ∧
      cost W.δ y ≤ cost W.δ x + bill W K H n := by
  refine ⟨_,maintains_promote _ _ _,promote_sees _ lo _,?_⟩
  rw [← cap_word i hH]
  refine (promote_cost (sees_low lo ..) (emits_anchor _ _ le_rfl)
    (emits_anchor _ _ hH) W.nonneg).trans ?_
  rw [cap_anchor_zero, sub_zero]

lemma cash_word [Gear] {W : Web} [FineWeb W] {i}
    (hH : 0 ≤ H) {x : State (W.B i).geo (word K W.p n).lab}
    {u : Word K W.p n → 𝓞 K}
    (h : Bath W.p m H x u) (inj : Function.Injective (red K W.p m ∘ u)) :
    bill W K H n ≤ cost W.δ x := by
  have e : Sees (Em.c _ (word K W.p n) H) x id :=
    post_fiber h (fun _ _ h => inj h)
  rw [← cap_word i hH]
  exact (le_add_of_nonneg_right (mul_nonneg W.nonneg (sq_nonneg _))).trans
    (fresh e (emits_anchor _ _ hH) W.nonneg)

section Contract

variable [Gear] [Echo.API G]

lemma reads_contract {R : Type} [AddCommGroup R] {P P' : Echo G R} {t : ℝ} {u}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (c : P.ContractsTo t P')
    (lo : LowAll x 0) (h : P.Reads x u) :
    P'.Reads (interp 0 x t) u := by
  have f := P.display_rep.fits
  obtain ⟨f',e⟩ := c.atFit f
  apply (f'.rep.reads_iff (Gear.low_interp low_origin lo ht)).mpr
  rw [← e]
  have origin (A : AL) (m : Map X A.lab) : Emit (G := G) A m 0 0 := by
    simpa using emit_anchor G A m (le_refl 0)
  exact Gear.emit_interp (origin _ _) ((f.rep.reads_iff lo).mp h) ht

end Contract

lemma log_half (p : Nat.Primes) : 1/2 ≤ log (p:ℕ) :=
  (show 1/2 ≤ log 2 by linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]).trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast p.property.two_le))

lemma cash_ramp [Gear] [Echo.API G] [FiniteAPI G]
    [Fact (p:ℕ).Prime]
    {J : Band K.G} {S : Slots G K} {σ : K →+* Cp (p:ℕ)}
    (geom : Slots.Geometry S σ)
    (short : J.span ≤ 1/2) (hH : 0 < H) (hδ : 0 ≤ δ)
    {x : State G (word K p n).lab}
    (lo : LowAll x 0) (read : (S.ramp J Set.univ n H).Reads x OKMod.rep) :
    J.mass * n * H / 2 ≤ cost δ x := by
  have cheap : lon x ≤ cost δ x := le_add_of_nonneg_right (mul_nonneg hδ (sq_nonneg _))
  apply le_trans _ cheap
  by_cases hn : n = 0
  · have := fresh_lon (sees_low lo (word K p n) id)
    simp only [Em.state_c,anchor_zero,lon_zero] at this
    simpa [hn] using this
  let t := min 1 (log (p:ℕ) * exp J.left / H)
  have ht : 0 < t := lt_min one_pos
    (div_pos (mul_pos (lt_of_lt_of_le (by norm_num) (log_half p)) (exp_pos _)) hH)
  have tiny : t*H ≤ log (p:ℕ) * exp J.left := (le_div_iff₀ hH).mp (min_le_right ..)
  have htH : 0 ≤ t * H := by positivity
  have tr : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.le,min_le_left ..⟩
  have s := short.trans (log_half p)
  have fits : (S.ramp J Set.univ n (t*H)).Fits (redAdd K p n) := by
    have q := geom.box_fits_small Set.univ n (J := J) (b := 1) (by simpa using s) tiny
    rw [one_mul] at q
    exact q.down (geom.ramp_le_box _ _ _ htH)
  let r := (S.ramp J Set.univ n (t*H)).view (redAdd K p n)
  have h := reads_contract tr (geom.ramp_contracts _ _ _ hH.le tr.1 tr.2) lo read
  have seen : Sees r (interp 0 x t) (red K p n ∘ OKMod.rep) :=
    (fits.rep.reads_iff (Gear.low_interp low_origin lo tr)).mp h
  rw [show red K p n ∘ OKMod.rep = id from funext red_rep] at seen
  have gain := fresh_lon seen
  rw [show lon r.state = _ from fits.rep.details.lon_eq, geom.ramp_len _ _ hn htH,
    MeasureTheory.probReal_univ, Gear.lon_interp x tr] at gain
  apply le_of_mul_le_mul_left _ ht
  apply le_trans _ gain
  linarith only [mul_nonneg J.mass_nonneg htH]

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
