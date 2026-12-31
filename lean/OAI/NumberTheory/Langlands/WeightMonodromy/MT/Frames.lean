module

public import OAI.Analysis.Langlands.Square.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Window frames

Paper 7 wave-jets. Our images specify the **temperature**, not the energy;
the latter is obtained by multiplying by the radius. The temperature is
usually an excess over a baseline floor zero. The radial coordinate of
`Xi` is negative log radius. Conditions are a.e. for the `rays` measure.
Widths, energies and precisions use natural log units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open Analysis.Langlands.Square Filter MeasureTheory Set

abbrev Image := Xi → ℝ

/-- Support restriction, in negative log radius. -/
def InBand (g : Image) (I : Set ℝ) : Prop :=
  ∀ᵐ x ∂rays, g x ≠ 0 → x.2 ∈ I

def EnergyLE (g : Image) (m : ℝ) : Prop :=
  ∀ᵐ x ∂rays, radius x * g x ≤ m

def TopLE (g : Image) (t : ℝ) : Prop :=
  ∀ᵐ x ∂rays, g x ≤ t

def Narrow (w : ℝ) (I : Set ℝ) : Prop :=
  ∃ a, I ⊆ Icc a (a + w)

structure Frame (g : Image) : Prop where
  reg : MemLp g ⊤ rays
  nonneg : ∀ᵐ x ∂rays, 0 ≤ g x
  support : ∃ a b, InBand g (Icc a b)

structure Mask (g : Image) (I : Set ℝ) : Prop extends Frame g where
  band : InBand g I

variable {g h : Image} {I J : Set ℝ} {w : ℝ}

lemma Narrow.subset (p : Narrow w I) (h : J ⊆ I) : Narrow w J := by
  obtain ⟨a,hI⟩ := p
  exact ⟨a,h.trans hI⟩

lemma Narrow.mono (p : Narrow w I) {w'} (h : w ≤ w') : Narrow w' I := by
  obtain ⟨a,hI⟩ := p
  exact ⟨a, hI.trans (Icc_subset_Icc_right (by gcongr))⟩

lemma narrow_Icc {a b : ℝ} (h : b - a ≤ w) : Narrow w (Icc a b) :=
  ⟨a,Icc_subset_Icc_right (sub_le_iff_le_add'.mp h)⟩

lemma InBand.widen (p : InBand g I) (h : I ⊆ J) : InBand g J :=
  p.mono fun _ hi hn => h (hi hn)

lemma InBand.inter (p : InBand g I) (q : InBand g J) : InBand g (I ∩ J) :=
  (p.and q).mono fun _ hi hn => ⟨hi.1 hn, hi.2 hn⟩

lemma InBand.transfer (p : InBand g I)
    (e : ∀ᵐ x ∂rays, g x = 0 → h x = 0) : InBand h I :=
  (p.and e).mono fun _ hi hn => hi.1 fun z => hn (hi.2 z)

lemma InBand.weaken (p : InBand g I) (n : ∀ᵐ x ∂rays, 0 ≤ h x) (e : h ≤ᵐ[rays] g) : InBand h I :=
  p.transfer ((n.and e).mono fun _ hi z => le_antisymm (hi.2.trans_eq z) hi.1)

lemma InBand.sup (p : InBand g I) (q : InBand h I) : InBand (g ⊔ h) I := by
  filter_upwards [p,q] with x hp hq
  contrapose!
  intro hz
  exact show g x ⊔ h x = 0 from by rw [not_ne_iff.mp (mt hp hz), not_ne_iff.mp (mt hq hz), sup_idem]

lemma InBand.indicator (p : InBand g I) (s : Set Xi) : InBand (s.indicator g) I :=
  p.transfer (Eventually.of_forall fun x z => by by_cases hx : x ∈ s <;> simp [hx,z])

lemma mask_of_memLp (p : Narrow w I) (hl : MemLp g ⊤ rays)
    (hn : ∀ᵐ x ∂rays, 0 ≤ g x) (hi : InBand g I) :
    Mask g I := by
  obtain ⟨_, hs⟩ := p
  exact ⟨⟨hl,hn,_,_,hi.widen hs⟩,hi⟩

lemma inBand_zero (I) : InBand 0 I :=
  Eventually.of_forall fun _ h => False.elim (h rfl)

lemma frame_zero : Frame 0 :=
  ⟨MemLp.zero,Eventually.of_forall fun _ => le_rfl,0,0,inBand_zero _⟩

lemma mask_zero (I) : Mask 0 I := ⟨frame_zero,inBand_zero _⟩

lemma Frame.congr (p : Frame g) (e : g =ᵐ[rays] h) : Frame h := by
  obtain ⟨a,b,hi⟩ := p.support
  exact ⟨p.reg.ae_eq e, (p.nonneg.and e).mono fun _ hj => hj.1.trans_eq hj.2,
    a,b,hi.transfer (e.mono fun _ z y => z.symm.trans y)⟩

lemma Frame.of_le (p : Frame g) (hm : AEMeasurable h rays)
    (hn : ∀ᵐ x ∂rays, 0 ≤ h x) (he : h ≤ᵐ[rays] g) : Frame h := by
  obtain ⟨a,b,hi⟩ := p.support
  refine ⟨p.reg.mono' hm.aestronglyMeasurable ?_,hn,a,b,hi.weaken hn he⟩
  filter_upwards [hn,he] with x hx hg
  rwa [Real.norm_of_nonneg hx]

lemma Frame.pairBand (p : Frame g) (q : Frame h) :
    ∃ a b, InBand g (Icc a b) ∧ InBand h (Icc a b) := by
  obtain ⟨_,_,hi⟩ := p.support
  obtain ⟨_,_,hj⟩ := q.support
  exact ⟨_,_, hi.widen (Icc_subset_Icc (min_le_left ..) (le_max_left ..)),
    hj.widen (Icc_subset_Icc (min_le_right ..) (le_max_right ..))⟩

lemma Frame.sup (p : Frame g) (q : Frame h) : Frame (g ⊔ h) := by
  obtain ⟨_,_,hi,hj⟩ := p.pairBand q
  exact ⟨p.reg.sup q.reg,p.nonneg.mono fun _ h => le_sup_of_le_left h,
    _,_,hi.sup hj⟩

lemma Frame.inf (p : Frame g) (q : Frame h) : Frame (g ⊓ h) :=
  p.of_le (p.reg.inf q.reg).aestronglyMeasurable.aemeasurable
    ((p.nonneg.and q.nonneg).mono fun _ z => le_inf z.1 z.2)
    (Eventually.of_forall fun _ => inf_le_left)

lemma Frame.indicator (p : Frame g) {s : Set Xi} (hs : MeasurableSet s) :
    Frame (s.indicator g) := by
  obtain ⟨_,_,hi⟩ := p.support
  refine ⟨p.reg.indicator hs, ?_, _,_, hi.indicator _⟩
  filter_upwards [p.nonneg] with x hx
  by_cases h : x ∈ s <;> simp [h,hx]

lemma Mask.of_le (p : Mask g I) (hm : AEMeasurable h rays)
    (hn : ∀ᵐ x ∂rays, 0 ≤ h x) (he : h ≤ᵐ[rays] g) : Mask h I :=
  ⟨p.toFrame.of_le hm hn he,p.band.weaken hn he⟩

lemma Mask.sup (p : Mask g I) (q : Mask h I) : Mask (g ⊔ h) I :=
  ⟨p.toFrame.sup q.toFrame,p.band.sup q.band⟩

lemma Mask.indicator (p : Mask g I) {s : Set Xi} (hs : MeasurableSet s) :
    Mask (s.indicator g) I :=
  ⟨p.toFrame.indicator hs,p.band.indicator _⟩

lemma Mask.widen (p : Mask g I) (h : I ⊆ J) : Mask g J :=
  ⟨p.toFrame,p.band.widen h⟩

variable {m : ℝ}

lemma EnergyLE.weaken (p : EnergyLE g m) (he : h ≤ᵐ[rays] g) : EnergyLE h m :=
  (p.and he).mono fun x q =>
    (mul_le_mul_of_nonneg_left q.2 (radius_pos x).le).trans q.1

lemma EnergyLE.sup (p : EnergyLE g m) (q : EnergyLE h m) :
    EnergyLE (g ⊔ h) m := by
  filter_upwards [p,q] with x hx hy
  change radius x * max (g x) (h x) ≤ m
  rw [mul_max_of_nonneg _ _ (radius_pos x).le]
  exact max_le hx hy

lemma energyLE_zero (hm : 0 ≤ m) : EnergyLE 0 m :=
  Eventually.of_forall fun _ => by simpa

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
