module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Cluster
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Choir
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.ApertureOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.OctaveFrame
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Plateau
import OAI.Analysis.Langlands.Growth.Tactic

/-! Weather for clusters at deep palettes. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter
open scoped _root_.Topology

variable {I : Type} {U : UFrame I}
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Frame U}

namespace Choir

variable {ι : Type} [Fintype ι] (z : Choir m s ι)

abbrev Kit := ∀ i, (z.flute i).CaseFlag

lemma water (a : Set ι) :
    ∀ᶠ i in U.f, (z.flute i).water a = a.ncard :=
  z.mark_mass a


lemma water_small (a : Set ι) (r : ℝ) :
    ∀ᶠ i in U.f, r*(z.flute i).water a ≤ (s i).M^500 := by
  have g : ∀ᶠ i in U.f, r*a.ncard ≤ (s i).M^500 := by growth [s.huge]
  filter_upwards [g,z.water a] with i h w
  rwa [w]

def freeze (u : Set ι) (t : ℝ) : z.Kit := fun i => (z.flute i).freeze u t

lemma bath_tame : s.Tame z.bath := z.bass.tame (woven_mod s)

lemma freeze_tame (u) {t : ℝ} (ht : 0 ≤ t) : s.Tame (z.freeze u t) := by
  apply tame_add z.bath_tame
  exact (soft_hum ((z.water_small u (t^2)).mono fun i hi =>
    ⟨_,hi,((z.flute i).frost_hum u).scale ht⟩)).tame (woven_mod s)

variable (W : Window) (d : ι → ℤ)

abbrev mapNote (C : z.Kit) (a : Set ι) (i) :=
  (z.flute i).cluster (C i) a (fun k => (s i).deep W.p (d k))

lemma clear_mapNote {C} (tc : s.Tame C) (a) : s.Clear (z.mapNote W d C a) := by
  have w := (z.water_small a 1).mono (fun i h => (one_mul _).symm.le.trans h)
  exact ⟨tc, .of_forall fun i => (z.flute i).cluster_opp _ _ _,
    ⟨_,woven_mod s,fun _ => soft_hum (w.mono fun i h =>
      ⟨_,h,(z.flute i).hot_hum ..⟩)⟩,

    ⟨_,woven_mod s,fun _ => soft_hum (w.mono fun i h =>
      ⟨_,h,(z.flute i).cold_hum ..⟩)⟩⟩

variable {W} (hw : W.p ∈ z.S) (r : Arc)

include hw
lemma sky_good : ∀ᶠ i in U.f, (z.g i).K.good W.p := by
  exact .of_forall fun i => z.law.good i _ hw

lemma sky_sound (i b) : (z.sky i W b).Sound W.p :=
  z.law.skyview i W (z.law.good i _ hw) b

variable (W) in
def feeDeep (C : z.Kit) (a : Set ι) (i) :=
  (z.mapNote W d C a i).deep (z.y i) (z.sky i) (s i) W r



omit hw in
private lemma spill {f g : I → ℝ} (h : s.CostLE (U.cls f) (3 * U.cls g))
    (hg : ∀ᶠ i in U.f, g i ≤ (s i).M^57) :
    ∀ᶠ i in U.f, f i ≤ (s i).M^58 := by
  unfold Frame.CostLE at h
  have w : max (U.cls f - 3 * U.cls g) 0 ≤ 1 := by growth [s.huge,h]
  have x := le_trans (le_max_left ..) w
  ultra at x
  have c : ∀ᶠ i in U.f, 3*(s i).M^57 + 1 ≤ (s i).M^58 := by growth [s.huge]
  filter_upwards [x,hg,c] with i a b c
  linarith


omit hw in
lemma d_small (s : Frame U) {x} (hx : 0 < x) :
    ∀ᶠ i in U.f, (s i).d ≤ x := by
  growth unfold [Scale.d] [s.huge,hx]

lemma feeDeep_single (k : ι) :
    ∀ᶠ i in U.f, z.feeDeep W d r z.bath {k} i ≤ (s i).M^58 := by
  classical
  refine spill (z.law.clear.deep W (z.sky_good hw) r
    (z.clear_mapNote W d z.bath_tame {k}) (d k)) ?_
  filter_upwards [z.law.reprise,s.mid_depth W.p r (d k), d_small s r.len_pos] with i h v u
  refine le_trans
    (Flute.charge_slot (z.sky_sound hw i _) (fun k => (s i).deep W.p (d k))
      (z.law.sound i).toSlotLaw k)
    (h.bill v ?_)
  simpa using u

lemma feeDeep_set (a : Set ι) :
    ∀ᶠ i in U.f, z.feeDeep W d r z.bath a i ≤ a.ncard * (s i).M^58 := by
  induction a,a.toFinite using Set.Finite.induction_on with
  | empty =>
    refine .of_forall fun i => ?_
    simp only [Set.ncard_empty, Nat.cast_zero,zero_mul]
    exact (Flute.charge_empty (z.sky_sound hw i _) ..).le
  | @insert k a e _ ih =>
    filter_upwards [z.feeDeep_single d hw r k,ih] with i h g
    rw [Set.ncard_insert_of_notMem e,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm,
      Set.insert_eq]
    exact le_trans (Flute.charge_union (z.sky_sound hw i _) _ _
      (Set.disjoint_singleton_left.mpr e) 0) (add_le_add h g)


variable (W) in
abbrev chart (u : Set ι) (t : ℝ) :=
  z.mapNote W d (z.freeze u t) Set.univ

lemma chart_valid (u) {t} (ht : 0 ≤ t) :
    s.Valid (Frame.report z.y z.sky (z.chart W d u t) W r) := by
  apply z.law.clear.valid W (z.sky_good hw) r (z.clear_mapNote _ _ (z.freeze_tame u ht) _)
  let a : Set ι := Set.univ
  change U.cls (z.feeDeep W d r (z.freeze u t) a) ≤ s.M^60
  unfold Frame.M
  ultra
  have c : ∀ᶠ i in U.f, a.ncard * (s i).M^58 + 2 * (t * √u.ncard * √a.ncard) ≤ (s i).M^60 := by
    growth [s.huge]
  filter_upwards [c,z.feeDeep_set d hw r a,z.water u,z.water a] with i k g wu wa
  refine le_trans ?_ k
  refine le_trans (Flute.charge_shift (z.sky_sound hw i _) ((z.flute i).freeze u t) _ _ _
    (z.flute i).bath) ?_
  apply add_le_add
  · exact g
  · rw [wa,←wu,Flute.freeze_dist _ _ ht]

end Choir

namespace Programs
open Cardinal

lemma countable {α : Type} [Countable α] : #α ≤ 𝔠 :=
  mk_le_aleph0.trans aleph0_lt_continuum.le

lemma prod {α β : Type} (ha : #α ≤ 𝔠) (hb : #β ≤ 𝔠) : #(α × β) ≤ 𝔠 := by
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' ha hb).trans continuum_mul_self.le

lemma band {L} : #(_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand L) ≤ 𝔠 := by
  refine le_trans (mk_le_of_injective (f := fun b => (b.lo,b.hi)) ?_)
    (prod mk_real.le mk_real.le)
  rintro ⟨⟩ ⟨⟩
  simp

lemma box {L} : #(_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Box L) ≤ 𝔠 := by
  refine le_trans (mk_le_of_injective (f := fun b => (b.band,b.age)) ?_)
    (prod band mk_real.le)
  rintro ⟨⟩ ⟨⟩
  simp

lemma window : #Window ≤ 𝔠 := by
  refine le_trans (mk_le_of_injective (f := fun w => (w.p,w.a,w.b)) ?_)
    (prod countable (prod mk_real.le mk_real.le))
  rintro ⟨⟩ ⟨⟩
  simp

end Programs


namespace Choir

variable {ι : Type} [Fintype ι] (z : Choir m s ι)

def Watch (j : I → ℕ) : Prop :=
  ∀ {W : Window}, W.p ∈ z.S → ∀ (d : ι → ℤ) u {t}, 0 ≤ t →
    ∀ {a : Arc}, a.len ≤ finalBandwidth →
    ∀ (m n : ℤ) {x y : ℝ}, 0 < x → (∃ l, y = octave l * x) →
      Tendsto (fun i =>
        (z.chart W d u t i).now (z.y i) (z.sky i) W (j i) a m x -
        (z.chart W d u t i).now (z.y i) (z.sky i) W (j i) a n y) U.f (𝓝 0)

open Cardinal Programs in
lemma watch : ∃ j, s.Center j ∧ z.Watch j := by
  let K := {W : Window // W.p ∈ z.S} × (ι → ℤ) × Set ι × {t : ℝ // 0 ≤ t} × Arc
  have card : #K ≤ #ℝ :=
    (prod ((mk_subtype_le _).trans window)
      (prod Programs.countable (prod Programs.countable
        (prod ((mk_subtype_le _).trans mk_real.le) band)))).trans mk_real.ge
  obtain ⟨j,hc,fair⟩ := s.plateau (K:=K) (fun (⟨W,_⟩,d,u,⟨t,_⟩,a) =>
      Frame.report z.y z.sky (z.chart W d u t) W a)
    (z.law.strong.mono card.some)
    (fun ⟨⟨_,hw⟩,_,_,⟨_,ht⟩,_⟩ => z.chart_valid _ hw _ _ ht)

  refine ⟨j,hc,?_⟩
  intro W hw d u t ht a ha
  obtain ⟨r,hg⟩ := s.guard W.p j ha
  exact fun k l _ _ hx hy => Frame.read_compare hc hg (z.chart_valid d hw r u ht)
    (fair ⟨⟨W,hw⟩,d,u,⟨t,ht⟩,r⟩) k l hx hy

end Choir
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
