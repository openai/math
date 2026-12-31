module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Options
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RatAbel
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Sampling
import Mathlib.Tactic.Linarith

/-!
# Thick windows

Two estimates: a normalized rank limit and negligible shortfall. Thus
no rank is lost around slope zero seen on a growing local scale.

Projections use the quotient rule. Thickness at a high part is
detected by secants of the call option.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open Filter Topology ArithmeticIntersections Arith

variable {R : Arith} [Compatible R] {I : Type}

/-- Degree weight and slope scale. -/
structure Coin (I : Type) where
  p : I → ℝ
  s : I → ℝ
  nonneg i : 0 ≤ p i
  slope_nonneg i : 0 ≤ s i

variable (w : Coin I) (U : Filter I)

namespace Coin

def r (i) := w.p i * w.s i

theorem r_nonneg i : 0 ≤ w.r i := mul_nonneg (w.nonneg i) (w.slope_nonneg i)

def len (t : R.SlopeTilt) (i : I) : Length t.cat ℝ where
  toFun x := w.p i * t.length x
  nonneg x := mul_nonneg (w.nonneg i) (t.length.nonneg x)
  add h := by rw [t.length.add h,mul_add]
  zero := by rw [t.length.zero,mul_zero]

theorem sb (t : R.SlopeTilt) (i) {X : t.cat} (u : Sb X) :
    (w.len t i).sb u = w.p i * t.length.sb u := rfl

def High : Prop := Tendsto w.s U atTop

def Light (X : I → R.C) : Prop :=
  Tendsto (fun i => w.p i * R.rk (X i)) U (𝓝 0)

def Thin (X : I → R.C) : Prop :=
  Tendsto (fun i => w.r i * R.rk (X i)) U (𝓝 0)

structure Thick (X : I → R.C) (a : ℝ) : Prop where
  rk : Tendsto (fun i => w.r i * R.rk (X i)) U (𝓝 a)
  short : Tendsto (fun i => w.p i * R.shortfall (w.s i) (X i)) U (𝓝 0)

variable {w U} {X Y Z : I → R.C} {a b : ℝ}

omit [Compatible R] in
theorem light_of_rank (hw : w.High U)
    (h : Tendsto (fun i => w.r i * R.rk (X i)) U (𝓝 a)) :
    w.Light U X := by
  apply (h.div_atTop hw).congr'
  filter_upwards [(show Tendsto _ _ _ from hw).eventually (eventually_gt_atTop 0)] with i hi
  exact (div_eq_iff (ne_of_gt hi)).mpr (by unfold r; ring)

omit [Compatible R] in
theorem Thin.light (hw : w.High U) (h : w.Thin U X) : w.Light U X :=
  light_of_rank hw h

omit [Compatible R] in
theorem Light.tensor (h : w.Light U X) (Y : R.C) :
    w.Light U (fun i => X i ⊗ₒ Y) := by
  unfold Light at *
  rw [← zero_mul (R.rk Y)]
  simpa only [R.rk_tensor, mul_assoc] using h.mul_const (R.rk Y)

namespace Thick

omit [Compatible R] in
theorem light (hw : w.High U) (h : w.Thick U X a) : w.Light U X :=
  light_of_rank hw h.rk

theorem iso (h : w.Thick U X a) (e : ∀ i, IsoA (X i) (Y i)) :
    w.Thick U Y a :=
  ⟨h.rk.congr' (.of_forall fun i => congrArg _ (R.rk_iso (e i))),
   h.short.congr' (.of_forall fun i => congrArg _ (R.shortfall_iso _ (e i)))⟩

theorem quotient {f : ∀ i, Mor (X i) (Y i)} {g : ∀ i, Mor (Y i) (Z i)}
    (h : ∀ i, ShortExactA (f i) (g i))
    (hx : w.Thick U X a) (hy : w.Thick U Y b) :
    w.Thick U Z (b - a) where
  rk := (hy.rk.sub hx.rk).congr' (.of_forall fun i => by
    dsimp only; rw [R.rk_exact (h i), mul_add, add_sub_cancel_left])
  short := squeeze_zero
    (fun i => mul_nonneg (w.nonneg i) (R.shortfall_nonneg ..))
    (fun i => mul_le_mul_of_nonneg_left (R.shortfall_epi _ (h i).epic) (w.nonneg i))
    hy.short

theorem tensor (hw : w.High U) (h : w.Thick U X a) (Y : R.C) [IsBundle Y] :
    w.Thick U (fun i => X i ⊗ₒ Y) (a * R.rk Y) where
  rk := by simpa only [R.rk_tensor, mul_assoc] using h.rk.mul_const (R.rk Y)
  short := by
    have t := h.light hw
    unfold Light at t
    have l := (h.short.mul_const (R.rk Y)).add (t.mul_const (R.shortfall 0 Y))
    rw [zero_mul,zero_mul,add_zero] at l

    refine squeeze_zero (fun i => mul_nonneg (w.nonneg i) (R.shortfall_nonneg ..)) ?_ l
    intro i
    rw [mul_assoc,mul_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (w.nonneg i)
    simpa only [add_zero] using R.shortfall_tensor_upper (w.s i) 0 (X i) Y

/-- The low tail has negligible rank. -/
theorem tail (h : w.Thick U X a) :
    w.Thin U (fun i => (R.trunc 0 (X i)).quot) := by
  refine squeeze_zero (fun i => mul_nonneg (w.r_nonneg i) (R.rk_nonneg _)) ?_ h.short
  intro i
  rw [r,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((R.shortfall_of_low _ _ (R.trunc_lt 0 _).le).trans
    (R.shortfall_epi _ (R.trunc 0 (X i)).proj_epic)) (w.nonneg i)

/-- Affine comparison at two secants suffices. -/
theorem of_secants {t σ : I → ℝ}
    (ht : ∀ᶠ i in U, w.s i ≤ t i)
    (hr : Tendsto (fun i => w.r i * σ i) U (𝓝 a))
    (h : Tendsto (fun i => w.p i * (R.call (t i) (X i) - R.call 0 (X i) + t i * σ i)) U (𝓝 0))
    (k : Tendsto (fun i => w.p i * (R.call (- t i) (X i) - R.call 0 (X i) - t i * σ i))
      U (𝓝 0)) :
    w.Thick U (fun i => (R.trunc 0 (X i)).obj) a where
  short := by
    have l := h.add k
    rw [add_zero] at l
    refine squeeze_zero' (.of_forall fun i =>
      mul_nonneg (w.nonneg i) (R.shortfall_nonneg ..)) ?_ l
    filter_upwards [ht] with i hi
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (w.nonneg i)
    apply (R.shortfall_mono _ hi).trans
    linarith only [R.shortfall_high_le (t i) (X i)]
  rk := by
    let e i := R.rk (R.trunc 0 (X i)).obj - σ i
    have u : Tendsto (fun i => w.p i * t i * e i) U (𝓝 0) := by
      have l := h.neg
      rw [neg_zero] at l
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le l k (fun i => ?_) (fun i => ?_)
      · change -(_ * _) ≤ _
        rw [mul_assoc, ← mul_neg]
        apply mul_le_mul_of_nonneg_left _ (w.nonneg i)
        unfold e
        linarith only [R.call_support 0 (t i) (X i)]
      · rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (w.nonneg i)
        unfold e
        linarith only [R.call_support 0 (-t i) (X i)]
    have v : Tendsto (fun i => w.r i * e i) U (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero] at u ⊢
      refine squeeze_zero' (.of_forall fun i => norm_nonneg _) ?_ u
      filter_upwards [ht] with i hi
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w.r_nonneg i),
        abs_of_nonneg (w.nonneg i)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hi.trans (le_abs_self _)) (w.nonneg i)) (abs_nonneg _)
    simpa only [add_zero,e, ← mul_add, add_sub_cancel] using hr.add v

end Thick
end Coin

variable {C : Ac.{0}}

abbrev view (t : R.SlopeTilt) (F : I → AF C R.C) : I → AF C t.cat :=
  fun i => (F i).seq t.cut

variable {w U} {t : R.SlopeTilt} {F : I → AF C R.C}

def Cut.ob {X : C} (u : Cut (view t F) X) (i : I) : R.C :=
  t.window (u i)

namespace Panel

variable (p : Panel (view t F))
local notation "P" => p.exact

theorem sent {X Y : p.exact.cat} (f : Mor X Y) (i) :
    (t.cut.map ((F i).map ((P).incl.map f))).Sends
      (p.cut i ((P).incl X)) (p.cut i ((P).incl Y)) :=
  (P).allows_incl f i

/-- Sample observation. -/
def obs (i : I) : AF p.exact.cat R.RatCat :=
  (t.focus ((P).incl.seq (F i)) _ (fun f => p.sent f i)).seq R.toRat

theorem obs_map {X Y} (f : Mor X Y) (i) :
    (p.obs i).map f = R.toRat.map (t.track (p.sent f i)) := rfl

theorem len_obs (X) (i) :
    len R.RatCat (p.obs i X) = R.rk ((p.on ((P).incl X)).ob i) := rfl

theorem rk_obs {X Y} (f : Mor X Y) (i) :
    (len _).rk ((p.obs i).map f) = R.rk (t.track (p.sent f i)).range.obj :=
  ((len _).precomp_rk R.toRat_exact _).symm

theorem samples {U : UFrame I} (μ : C → ℝ)
    (thick : ∀ X, w.Thick U.f (p.on X).ob (μ X))
    (inv : ∀ {X Y}, IsoA X Y → μ X = μ Y) :
    Samples (w.len t) U p.obs w.r μ where
  nonneg := w.r_nonneg
  mass X := (thick _).rk
  inv := inv
  mono f h i := by
    obtain ⟨g,e⟩ := h.2
    refine R.toRat_exact.map_monic (t.track_monic ?_ (p.sent f i) (h.1 i))
    refine Mor.Monic.of_seq (g := (F i).map g) ?_
    rw [← AF.map_seq,e,AF.map_aid]
    exact (IsoA.refl _).hom_monic
  epi f h i := R.toRat_exact.map_epic (t.track_epic (p.sent f i) (h i))
  bound {X Y} f hf := by
    refine ⟨_, (thick ((P).incl Y)).short, .of_forall fun i => ?_⟩
    rw [rk_obs,Coin.r,mul_assoc,gap,Coin.sb,Coin.sb,← mul_sub,← mul_add]
    exact mul_le_mul_of_nonneg_left (t.deficit_track _ _ ((view t F i).map_isIso hf).monic)
      (w.nonneg i)

end Panel

omit [Compatible R] in
theorem len_rat (X : R.C) : len R.RatCat (R.toRat X) = R.rk X := rfl

private theorem pinch {X : R.C} {u v z : Sb (t.cut X)}
    {f : Mor X X} (hf : f = aid X) (h : (t.cut.map f).Sends u z)
    (hu : u ≤ v) (hv : v ≤ z) :
    (len _).rk (R.toRat.map (t.track h)) ≤ R.rk (t.window v) := by
  subst f
  obtain ⟨a,ha⟩ := (t.through (t.high u) v (t.out u)).mp ((t.shadow_out u).trans_le hu)
  obtain ⟨b,hb⟩ := (t.through (t.high v) z (t.out v)).mp ((t.shadow_out v).trans_le hv)
  have e : t.track h = a ≫ₐ b := t.ext_out (t.high _) (by
    rw [t.track_out, Mor.seq_aid,Mor.seq_assoc,hb,ha])
  rw [e,AF.map_seq]
  exact ((len _).rk_seq_le_left ..).trans ((len _).rk_le_tgt _)

namespace Palette

variable (p : Palette (view t F))

/-- Reassociated panel. -/
abbrev viewed : Panel (view t (fun i => p.wire.seq (F i))) := p.panel

/-- A generator has a sub-generator inclusion pinched through a thin cut. -/
def Collar (w : Coin I) (U : Filter I) : Prop :=
  ∀ {X} (u : Cut (view t F) X), p.basic u →
    ∃ u' : Cut (view t F) X, p.basic u' ∧ u' ≤ u ∧
      ∃ v : Cut (view t F) X, w.Thin U v.ob ∧ ∀ᶠ i in U, u' i ≤ v i ∧ v i ≤ u i

theorem vanish {U : UFrame I} (h : p.Collar w U.f) :
    p.Vanish U p.viewed.obs w.r := by
  intro X u hu
  obtain ⟨u',hu',e,v,k,h⟩ := h u hu
  refine ⟨u',Term.gen hu',e, squeeze_zero'
    (.of_forall fun i => mul_nonneg (w.r_nonneg i) ((len _).rk_nonneg _)) ?_ k⟩
  let f : Mor _ _ := narrow (Term.gen hu') (Term.gen hu) e
  filter_upwards [h] with i hi
  apply mul_le_mul_of_nonneg_left _ (w.r_nonneg i)
  exact pinch ((F i).map_aid X) (p.viewed.sent f i) hi.1 hi.2

end Palette

theorem Palette.thick_of_rows (p : Palette (view t F))
    {μ : C → ℝ} (hm : ∀ X Y, μ (bip X Y) = μ X + μ Y)
    (h : ∀ {X} (u : Cut (view t F) X), p.Row u → w.Thick U u.ob (μ X)) :
    ∀ {X} (u : Cut (view t F) X), p.Term u → w.Thick U u.ob (μ X) := by
  intro X u hu
  obtain ⟨Y,v,hv,rfl⟩ := hu.present
  have hr : p.Row (v.pull bip.inr) := hv.pull ⟨_,bip.inr_snd ..⟩
  have ex (i : I) :
      ShortExactA ((F i).map (bip.inr : Mor Y (bip X Y))) ((F i).map bip.fst) :=
    (bip.short_inr ..).of_iso (.refl _) ((F i).bipIso X Y).symm (.refl _)
      (by simp) (by simp)
  rw [← show μ (bip X Y) - μ Y = μ X by rw [hm,add_sub_cancel_right]]
  exact Coin.Thick.quotient
    (fun i => t.track_short (ex i).monic (ex i).exact
      (v.out bip.inr i) (v.into bip.fst i) rfl rfl)
    (h _ hr) (h _ hv)

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
