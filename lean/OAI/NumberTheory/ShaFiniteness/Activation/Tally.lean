module

public import OAI.NumberTheory.ShaFiniteness.Activation.Wedge
public import OAI.NumberTheory.ShaFiniteness.Direct.Cost

/-!
# Integrated costs for activation

The cut cost here will be *negative* degree. We integrate the corresponding
nonnegative deficit on a range of levels.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Activation
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Set
universe u

variable {L : Type u} [RankLat L]

/-- Cost above ambient. -/
def deficit (f : L → ℝ) (U : L) : ℝ := f U - f ⊤

/-- Cost with ambient minimum. -/
structure GoodCost (D : Set L) (f : L → ℝ) : Prop where
  base : IsBasisLattice D
  bot : f ⊥ = 0
  submod : ∀ U ∈ D, ∀ V ∈ D, f (U ⊓ V) + f (U ⊔ V) ≤ f U + f V
  nonneg : ∀ U ∈ D, 0 ≤ deficit f U

lemma GoodCost.separates {D : Set L} {f} (hf : GoodCost D f)
    {ι : Type} [Fintype ι] (b : Blocks L ι) (hb : ∀ i, b.block i ∈ D)
    (hs : ∑ i, f (b.block i) ≤ f ⊤) : b.Separates D f :=
  ⟨hf.base, hb, hf.bot, hf.submod, hs⟩

variable [FlagTheory.{u}]

/-- Integrated cost of upper cuts on `Ioc`. -/
def tally (f : L → ℝ) (x : F L) (a b : ℝ) :=
  ∫ t in Ioc a b, f (cut x t)

variable {D : Set L} {x y : F L} {a b c d : ℝ} {f g : L → ℝ}

lemma tally_mono (hx : Simple x) (hy : Simple y)
    (h : ∀ t ∈ Ioc a b, f (cut x t) ≤ g (cut y t)) : tally f x a b ≤ tally g y a b :=
  setIntegral_mono_on (hx.integrableOn _) (hy.integrableOn _) measurableSet_Ioc h

lemma tally_sub_le (hx : Simple x) (h : ∀ t, 0 ≤ f (cut x t)) (ha : c ≤ a) (hb : b ≤ d) :
    tally f x a b ≤ tally f x c d :=
  setIntegral_mono_set (hx.integrableOn _) (.of_forall h) (ae_of_all _ (Ioc_subset_Ioc ha hb))

lemma tally_nonneg (h : ∀ t, 0 ≤ f (cut x t)) : 0 ≤ tally f x a b := integral_nonneg h

lemma tally_const (x : F L) (r : ℝ) (hab : a ≤ b) :
    tally (fun _ => r) x a b = (b - a) * r := by
  simp [tally, Real.volume_real_Ioc, hab]

lemma tally_add (hx : Simple x) (f g : L → ℝ) (a b : ℝ) :
    tally (fun U => f U + g U) x a b = tally f x a b + tally g x a b :=
  integral_add (hx.integrableOn _) (hx.integrableOn _)

lemma tally_shift (f : L → ℝ) (x : F L) (s a b : ℝ) :
    tally f (shift x s) a b = tally f x (a-s) (b-s) := by
  unfold tally
  simp_rw [cut_shift]
  rw [← (measurePreserving_sub_right volume s).setIntegral_preimage_emb
    (MeasurableEquiv.subRight s).measurableEmbedding _ (Ioc (a-s) (b-s))]
  simp

namespace GoodCost
variable (hf : GoodCost D f)
include hf

lemma tally_eq (hx : Simple x) (h : InCap a b x) (hab : a ≤ b) :
    tally (deficit f) x a b = spread f x - b * f ⊤ := by
  unfold deficit tally
  rw [hx.spread_eq hf.bot h, integral_sub (hx.integrableOn _) (integrable_const _),
    setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul]
  ring

omit [FlagTheory] in
lemma deficit_sup {U V} (hU : U ∈ D) (hV : V ∈ D) :
    deficit f (U ⊔ V) ≤ deficit f U + deficit f V := by
  have h := hf.nonneg _ (hf.base.infClosed hU hV)
  unfold deficit at *
  linarith only [hf.submod _ hU _ hV, h]

lemma tally_sup (hx : SimpleOn D x) (hy : SimpleOn D y) (a b) :
    tally (deficit f) (x ⊔ y) a b ≤ tally (deficit f) x a b + tally (deficit f) y a b := by
  unfold tally
  rw [← integral_add (hx.simple.integrableOn _) (hy.simple.integrableOn _)]
  refine integral_mono ((hx.simple.sup hy.simple).integrableOn _)
    ((hx.simple.integrableOn _).add (hy.simple.integrableOn _)) fun t => ?_
  rw [cut_sup]
  exact hf.deficit_sup (hx.mem _) (hy.mem _)

lemma tally_cadd (hx : SimpleOn D x) (hy : SimpleOn D y)
    (h : InCap a b x) (h' : InCap c d y) (hab : a ≤ b) (hcd : c ≤ d) :
    tally (deficit f) (cadd x y) (a+c) (b+d) ≤
      tally (deficit f) x a b + tally (deficit f) y c d := by
  rw [hf.tally_eq hx.simple h hab, hf.tally_eq hy.simple h' hcd,
    hf.tally_eq (hx.simple.cadd hy.simple) (cap_cadd h h') (add_le_add hab hcd)]
  linarith only [hx.spread_cadd_le hy hf.base.toIsSublattice hf.bot hf.submod]

end GoodCost

lemma cadd_anchor_sup (x y : F L) (c : ℝ) :
    cadd x (anchor c ⊔ y) = shift x c ⊔ cadd x y := by
  obtain ⟨S, hS, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := hS.scores
  have ha := hS.anchor_mem c
  have hc := hS.flat.cadd_mem hx hy
  have hd := hS.shift_mem hx c
  have hm := hS.sup_mem ha hy
  refine h.eq_of_ae hS (hS.flat.cadd_mem hx hm) (hS.sup_mem hd hc) ?_
  filter_upwards [h.ae_cadd hx hy, h.ae_shift hx c, h.ae_anchor c,
    h.ae_cadd hx hm, h.ae_sup ha hy, h.ae_sup hd hc]
  intros
  simp [*, add_max]

lemma GoodCost.tally_cadd_tail (hf : GoodCost D f)
    (hx : SimpleOn D x) (hy : SimpleOn D y)
    (h : InCap a b x) (h' : y ≤ anchor d) (hab : a ≤ b) (hcd : c ≤ d) :
    tally (deficit f) (cadd x y) (b+c) (b+d) ≤
      tally (deficit f) x a b + tally (deficit f) y c d := by
  let z := anchor c ⊔ y
  have hz : SimpleOn D z :=
    (hf.base.simpleOn_anchor _).sup hy hf.base.toIsSublattice
  have hz' : InCap c d z := ⟨le_sup_left, sup_le (anchor_mono hcd) h'⟩
  have hcost := hf.tally_cadd hx hz h hz' hab hcd
  have he : tally (deficit f) z c d = tally (deficit f) y c d :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht => by
      simp [z, cut_sup, cut_anchor, ht.1.not_ge]
  rw [he] at hcost
  have hm := hx.cadd hz hf.base.toIsSublattice
  refine le_trans ?_ ((tally_sub_le hm.simple (fun t => hf.nonneg _ (hm.mem t))
    (add_le_add hab (le_refl c)) le_rfl).trans hcost)
  refine le_of_eq (setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_)
  simp [z, cadd_anchor_sup, cut_sup, cut_shift, h.cut_bot (lt_sub_iff_add_lt.mpr ht.1)]

/-- The tail tally of a cone sum, with an extra monotone tax, as used for
the shrunk fees in activation. -/
lemma GoodCost.tally_cadd_tax (hf : GoodCost D f)
    (hx : SimpleOn D x) (hy : SimpleOn D y)
    (h : InCap a b x) (h' : y ≤ anchor d) (hab : a ≤ b) (hcd : c ≤ d)
    {tax : L → ℝ} (htax : MonotoneOn tax D) :
    tally (fun U => deficit f U + tax U) (cadd x y) (b+c) (b+d) ≤
      tally (deficit f) x a b + tally (fun U => deficit f U + tax U) y c d := by
  have hm := hx.cadd hy hf.base.toIsSublattice
  have hn := hy.shift b
  have hle : cadd x y ≤ shift y b := (cadd_mono h.2 le_rfl).trans_eq (anchor_cadd ..)
  have he : tally tax (shift y b) (b+c) (b+d) = tally tax y c d := by simp [tally_shift]
  rw [tally_add hm.simple, tally_add hy.simple, ← add_assoc, ← he]
  apply add_le_add (hf.tally_cadd_tail hx hy h h' hab hcd)
  exact tally_mono hm.simple hn.simple fun t _ => htax (hm.mem t) (hn.mem t) (cut_mono hle t)

end OAI.NumberTheory.ShaFiniteness.Activation
