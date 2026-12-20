module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Slice
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Operations
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

/-!
# Divisor formula
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u v w

open SFT

variable {k E : Type} [Field k] [Field E]
variable {X Y Z : SchFT k} {d : ℕ}
variable {H : Coh.{u} k E} {c : H.C1} {t : H.Trace}

open RationalCycle Scheme.IdealSheafData

lemma divisor_exists (L : X.X.Line) (hg : L.GloballyGenerated) (x : X.X) :
    ∃ z : RationalCycle X, Divisor L x z := by
  obtain ⟨ι,_,s,hs⟩ := hg.exists_generates
  obtain ⟨i,hi⟩ := hs.exists_isUnit x
  obtain ⟨J,hJ⟩ := exists_ideal_line (hs.reg i)
  exact ⟨_, s i, hs.reg i, hi, pointIdeal x ⊔ J,
    fun y => by rw [stalk_sup, hJ], rfl⟩

lemma cuts (hx : SP X) (L : X.X.Line) : ∃ u : Op X, IsCut L u := by
  have := hx.sqp.2
  obtain ⟨M,hM⟩ := IsQuasiProjective.exists_isAmple X.π
  obtain ⟨d,ha,hb⟩ := (hM.eventually_globallyGenerated.and
    (hM.eventually_globallyGenerated_mul L)).exists
  choose a ha using divisor_exists (X := X) _ ha
  choose b hb using divisor_exists (X := X) _ hb
  exact ⟨Finsupp.linearCombination ℚ (fun x => b x - a x),
    fun x => ⟨_, _, _, _, by rfl, ha x, hb x, linearCombination_prime ..⟩⟩

namespace Weak

variable [CycleIntersection] [ChernIdentities.{u}] [CharZero E]
variable (w : H.Weak c)
include w

lemma divisor (hx : SP X) {L : X.X.Line} {x} {z : RationalCycle X} (h : Divisor L x z) :
    H.qcl c X z = H.cTotal c X L * H.prime c X x := by
  obtain ⟨s,hs,hn,I,hI,rfl⟩ := h
  rw [RationalCycle.fundamental, qcl_ofCycles, (deg_c c L).comm (by decide)]
  have e := hx.prime.cut x L s hs hn I hI
  rw [← w.cut_pow hx x L 1 rfl I _ (by rwa [iterate_one]), _root_.pow_one]
  intro y hy
  rw [mem_support_iff_stalk_ne_top, hI] at hy
  have h : y ∈ (pointIdeal x).support :=
    (mem_support_iff_stalk_ne_top _).mpr (ne_top_of_le_ne_top hy le_sup_left)
  rw [support_pointIdeal] at h
  have le : y ≤ x := specializes_iff_mem_closure.mpr h
  have lt : y < x := lt_of_le_not_ge le (by
    intro ge
    have eq := (Scheme.le_iff_specializes.mp le).antisymm ge
    have e' := eq.eq
    subst y
    rw [Ideal.span_singleton_eq_top.mpr hn, sup_top_eq] at hy
    exact hy rfl)
  have hc := Order.coheight_strictAnti lt (X.π.coheight_lt_top x)
  rw [coheight_eq X x, coheight_eq X y, Nat.cast_lt] at hc
  rwa [coheight_eq X y, Nat.cast_le]

lemma cut (hx : SP X) {L : X.X.Line} {u} (h : IsCut L u) (z : RationalCycle X) :
    H.qcl c X (u z) = H.cTotal c X L * H.qcl c X z := by
  induction z using RationalCycle.induction with
  | zero => simp
  | add _ _ hi hj => simp only [map_add, hi, hj, mul_add]
  | smul _ _ hi => rw [map_smul, qcl_smul, qcl_smul, hi, mul_smul_comm]
  | prime x =>
    obtain ⟨M,N,a,b,iso,ha,hb,e⟩ := h x
    rw [e, map_sub, w.divisor hx hb, w.divisor hx ha, qcl_prime, ← w.cTotal_iso hx iso,
      w.cTotal_mul hx, add_mul, add_sub_cancel_left]

lemma c_divisor (hx : SP X) {x} (g : GenPt x)
    (L : X.X.Line) (s : X.X.Raw) (hs : L.Reg s) (hn : IsUnit (s x))
    (I : X.X.IdealSheafData) (hI : ∀ y, I.stalk y = Ideal.span {s y}) :
    H.cTotal c X L = H.totalCycle c X 1 (X.fundamental 1 I) := by
  have := hx.reduced
  have e : pointIdeal x = ⊥ :=
    (point_ker (𝟙 X.X) g).trans (Scheme.Hom.ker_eq_bot_of_isIso _)
  have d : Divisor L x (RationalCycle.fundamental X 1 I) :=
    ⟨s,hs,hn,I,fun y => by rw [e, stalk_bot, bot_sup_eq, hI], by rw [cod, g.coe_zero]; simp⟩
  simpa only [RationalCycle.fundamental, qcl_ofCycles, w.generic hx g, mul_one] using
    (w.divisor hx d).symm

lemma unit (hx : SP X) : H.qcl c X (RationalCycle.unit X) = 1 := by
  rw [RationalCycle.unit, RationalCycle.fundamental, qcl_ofCycles, ← incl_cycle,
    w.fundamental hx 0 _ (fun _ _ => by simp), hx.prime.regular.closed_bot,
    w.splitting.power.ch_zero_line hx]; rfl

end Weak

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh
