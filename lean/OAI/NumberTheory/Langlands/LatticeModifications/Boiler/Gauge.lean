module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Fiscal
public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.SlabBasic
import OAI.NumberTheory.Langlands.Length.H
import Mathlib.Topology.Order.Real

/-!
# Clock of a full slab sleeve

Macroscopically, there is no distinction between a slab of thickness
`h` and one of thickness tending to `h`. The precise representative
of a cut at its bottom, however, is required here to capture all coupons
for the raised fee. Capture holds using the flatness and speed bounds
tier by tier.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Boiler

open Filter Mirror Epic Custodian
open scoped Ac Topology

open Depths in
private lemma bill {C : Ac} [Abel C] [TauDepth C] [Measured C]
    {X : C} (s : Sb X) {w h t b m ε : ℝ} (pw : 0 < w)
    (flat : (len C).Flat w s.quot) (bound : len C s.quot ≤ w*b*m)
    (pm : 0 < m) (pe : 0 < ε)
    (pt : 0 ≤ t) (hw : h ≤ w) (price : (h-t)*b ≤ ε) :
    gap (D t X) (s ⊔ D h X) ≤ ε*m := by
  rcases le_total h t with le | le
  · rw [gap_eq_zero.mpr ((D_anti le _).trans le_sup_right)]
    exact mul_nonneg pe.le pm.le
  have eq : s ⊔ D h X = s.proj.pull (D h s.quot) := by
    rw [← push_D _ s.proj_epic, Mor.pull_push, s.ker_proj, sup_comm]
  obtain ⟨r,hr⟩ := flat.linear
  rw [eq, ← Mor.gap_gc, push_D _ s.proj_epic, gap, inf_eq_right.mpr (D_anti le _),
    Sb.rk_eq, Sb.rk_eq, Length.sb_D, Length.sb_D, hr, hr, min_eq_left hw,
    min_eq_left (le.trans hw), max_eq_left pt, max_eq_left (pt.trans le),
    sub_sub_sub_cancel_left, ← sub_mul]
  rw [← (len C).h_killed flat.killed, hr, min_self, max_eq_left pw.le, mul_assoc] at bound
  refine (mul_le_mul_of_nonneg_left ((mul_le_mul_iff_right₀ pw).mp bound)
    (sub_nonneg.mpr le)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right price pm.le

variable {I : Type} {U : UFrame I} {g : I → Gear}

structure Pulse (U : UFrame I) (g : I → Gear) (a : I → ℝ) (h : ℝ) : Prop where
  pos : 0 < h
  lim : Tendsto a U.f (𝓝 h)
  room : ∀ᶠ i in U.f, h ≤ (g i).c.W
  years : ∀ᶠ i in U.f, 0 < a i ∧ a i ≤ (g i).c.W

variable {a : I → ℝ} {h : ℝ}

def layer (a : I → ℝ) (X : Wire g) : Plate g X := fun i => (g i).g.floor (a i) (X i)

variable {X : Wire g} {S : Type*}

structure Gauge (p : Register U g S X) (r : ℝ) : Prop where
  fiscal : p.Fiscal r
  width (i) : (p.crate.stall i).width = 1

namespace Gauge

variable {p : Register U g S X} {r : ℝ} (d : Gauge p r)
include d

lemma deep (s : Pulse U g a h) : p.crate.Deep h :=
  ⟨s.pos.le, s.room.mono fun _ h => by rw [d.width, one_mul]; exact h⟩

lemma pay (s : Pulse U g a h) :
    p.Pays (fun _ => h) (layer a X) := by
  let fee : S → ℝ := fun _ => h
  have cost : p.crate.Pays fee (layer a p.amb) := by
    intro n ε he
    obtain ⟨C,hC⟩ := d.fiscal.special.healthy.bound n
    have pr : ∀ᶠ i in U.f, (h - a i)*C ≤ ε :=
      ((tendsto_const_nhds (x := h)).sub s.lim |>.mul_const C).eventually
        (ge_mem_nhds (by rw [sub_self, zero_mul]; exact he))
    filter_upwards [pr, hC, s.room, s.years] with i u b w v x hx
    rw [Stall.bill, Stall.slice, d.width, one_mul, one_mul]
    exact bill _ (g i).c.pos (b x hx).1 (b x hx).2 (p.crate.stall i).mass_pos he v.1.le w u
  exact (d.fiscal.pays_post (Crate.deep_room (d.deep s)) cost).mono
    (d.fiscal.epi.mono fun _ e => (Depths.push_D _ e).ge)

lemma layer_full (s : Pulse U g a h) :
    p.Full (fun _ => h) (layer a X) := by
  apply d.fiscal.special.healthy.full (Crate.deep_room (d.deep s)) (d.pay s)
  intro ε he
  rw [d.fiscal.special.value (d.deep s)]
  have lim := s.lim.mul (d.fiscal.rank_limit s.pos (d.deep s))
  filter_upwards [lim.eventually (ge_mem_nhds (lt_add_of_pos_right _ he)), s.years, d.fiscal.epi]
    with i hi v e
  unfold Crate.cost
  let f := (g i).c.ev.map (p.send i)
  change gap _ (f.pull ((g i).g.floor (a i) (X i))) / _ ≤ _
  rw [← Mor.gap_gc, Mor.push_top, (show f.Epic from e).range,
    gap, top_inf_eq, Crate.cash, Stall.cash, d.width, one_mul]
  change (g i).g.thin (a i) (⊤ : (g i).c.Cut (X i)) / _ ≤ _
  rw [(g i).g.thin_top v.1.le v.2, mul_div_assoc]
  exact hi

lemma top : p.Full 0 ⊤ := by
  have dp : p.crate.Deep 0 :=
    ⟨le_rfl, .of_forall fun i => by rw [mul_zero]; exact (g i).c.pos.le⟩
  refine (d.fiscal.full_slice dp).congr (.of_forall fun i => ?_)
  unfold Register.slice
  rw [mul_zero, Depths.D_zero]
  rfl

lemma full_above (s : Pulse U g a h)
    {b : S → ℝ} (nn : 0 ≤ b) (le : ∀ i, b i ≤ h) :
    ∃ z, p.Full b z ∧ layer a X ≤ z := by
  obtain ⟨z,hz⟩ := d.fiscal.exists_full (show p.crate.Room b from ⟨nn,h,d.deep s,le⟩)
  let w := layer a X
  refine ⟨z ⊔ w, ⟨?_,fun u h => (hz.spans u h).trans <|
    Crate.Below.of_eventually (.of_forall fun _ => Mor.pull_mono _ le_sup_left)⟩,
    le_sup_right⟩
  exact (hz.pays.sup ((d.pay s).anti le)).mono
    (d.fiscal.epi.mono fun _ e => (e.pull_sup ..).le)

end Gauge

structure Tick (U : UFrame I) (g : I → Gear) where
  a : I → ℝ
  h : ℝ
  pulse : Pulse U g a h
  le : h ≤ 1/2
  bound (i) : a i ≤ 1/2
  deep (i) : 1 ≤ (g i).c.W → 1/4 ≤ a i
  ticks (i) : ∃ n : ℕ, (g i).c.W = n * a i

private lemma divide (w : ℝ) (hw : 0 < w) :
    ∃ x : ℝ, (0 < x ∧ x ≤ 1/2 ∧ 2*x ≤ w ∧
      ∀ r, 0 < r → r ≤ w → r / (2*r+2) ≤ x) ∧
      ∃ n : ℕ, w = n*x := by
  let n := ⌈2*w⌉₊ + 1
  have eq : (n : ℝ) = ⌈2*w⌉₊ + (1 : ℝ) := Nat.cast_succ _
  have lo := Nat.le_ceil (2*w)
  have cp : 0 < ⌈2*w⌉₊ := by positivity
  have ct : (1:ℝ) ≤ ⌈2*w⌉₊ := by exact_mod_cast cp
  have nn : (2:ℝ) ≤ n := by linarith
  have np : (0:ℝ) < n := by linarith
  refine ⟨w/n, ⟨by positivity, (div_le_iff₀ np).mpr (by linarith),
    ?_,fun r hr rw => ?_⟩, n,(mul_div_cancel₀ _ np.ne').symm⟩
  · rw [← mul_div_assoc, div_le_iff₀ np, mul_comm w]
    exact mul_le_mul_of_nonneg_right nn hw.le
  · have hi : (n : ℝ) ≤ 2*w+2 := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*w by positivity)]
    exact (div_le_div_iff₀ (by positivity) np).mpr
      ((mul_le_mul_of_nonneg_left hi hr.le).trans (by linarith))

theorem tick (w : ∃ w, 0 < w ∧ ∀ᶠ i in U.f, w ≤ (g i).c.W) : Nonempty (Tick U g) := by
  obtain ⟨w,hw,aw⟩ := w
  choose a ha ticks using fun i => divide _ (g i).c.pos
  have mem : ∀ᶠ i in U.f, a i ∈ Set.Icc (w/(2*w+2)) (1/2) :=
    aw.mono fun i hi => ⟨(ha i).2.2.2 _ hw hi, (ha i).2.1⟩
  obtain ⟨h,incl,lim⟩ := isCompact_Icc.ultrafilter_le_nhds (U.ultra.map a)
    (le_principal_iff.mpr mem)
  change Tendsto a U.f (𝓝 h) at lim
  have pos : 0 < h := lt_of_lt_of_le (by positivity) incl.1
  refine ⟨⟨a,h,⟨pos,lim,?_,?_⟩,incl.2,fun i => (ha i).2.1,?_,ticks⟩⟩
  · filter_upwards [lim.eventually (le_mem_nhds (half_lt_self pos))] with i hi
    change h/2 ≤ a i at hi
    linarith [(ha i).2.2.1]
  · exact .of_forall fun i => ⟨(ha i).1, by linarith [(ha i).2.2.1, (ha i).1]⟩
  · intro i h
    convert (ha i).2.2.2 1 one_pos h using 1
    norm_num

namespace Tick

variable (t : Tick U g) {η : ℝ}

def Shift (U : UFrame I) (g : I → Gear) (η : ℝ) : Prop :=
  0 ≤ η ∧ η ≤ 1/2 ∧ ((∀ᶠ i in U.f, 1 ≤ (g i).c.W) ∨ η = 0)

lemma shift (s : Shift U g η) : Pulse U g (fun i => t.a i + η) (t.h + η) := by
  refine ⟨add_pos_of_pos_of_nonneg t.pulse.pos s.1, t.pulse.lim.add_const η, ?_, ?_⟩
  · rcases s.2.2 with h | rfl
    · exact h.mono fun _ hi => le_trans (by linarith [t.le, s.2.1]) hi
    · simpa only [add_zero] using t.pulse.room
  · rcases s.2.2 with h | rfl
    · exact (t.pulse.years.and h).mono fun i hi =>
        ⟨add_pos_of_pos_of_nonneg hi.1.1 s.1, le_trans (by linarith [t.bound i,s.2.1]) hi.2⟩
    · simpa only [add_zero] using t.pulse.years

lemma years (s : Shift U g η) {e B : ℝ} (hp : 0 < e) (cost : η*B ≤ e/8) :
    ∀ᶠ i in U.f, 0 ≤ t.a i ∧ t.a i + η ≤ min (g i).c.W 1 ∧ η*B ≤ t.a i*(e/2) := by
  have deep : ∀ᶠ i in U.f, η = 0 ∨ 1/4 ≤ t.a i :=
    s.2.2.elim (fun h => h.mono fun i hi => .inr (t.deep i hi))
      fun z => .of_forall fun _ => .inl z
  filter_upwards [t.pulse.years,(t.shift s).years,deep] with i ha hb hd
  refine ⟨ha.1.le, le_min hb.2 (by linarith [t.bound i,s.2.1]), ?_⟩
  rcases hd with z|d
  · rw [z,zero_mul]
    exact mul_nonneg ha.1.le (by positivity)
  · exact cost.trans ((show e/8 = (1/4)*(e/2) by ring).trans_le
      (mul_le_mul_of_nonneg_right d (by positivity)))

end Tick
end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
