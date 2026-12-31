module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Clip.Defect
public import OAI.Combinatorics.Langlands.RankFn
public import Mathlib.Order.Sublattice
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Window ultralimits

A representative in the pointed window need only be bounded in shift *up to
vanishing gap*. In particular the represented element needn't change if
the representative is adjusted dramatically on a thin slice. This convention
will streamline the transfer and comparison of points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

namespace UL

open Combinatorics.Langlands

open Filter Topology
theorem tendsto_lim {I} (u : Ultrafilter I) {x : I → ℝ} {a b : ℝ}
    (ha : ∀ᶠ i in u.toFilter, a ≤ x i) (hb : ∀ᶠ i in u.toFilter, x i ≤ b) :
    Tendsto x u (𝓝 (limUnder u x)) := by
  apply tendsto_nhds_limUnder
  have h : (u.map x : Filter ℝ) ≤ 𝓟 (Set.Icc a b) :=
    le_principal_iff.mpr (show ∀ᶠ i in u.toFilter, x i ∈ Set.Icc a b from ha.and hb)
  obtain ⟨z, -, hz⟩ := isCompact_Icc.ultrafilter_le_nhds _ h
  exact ⟨z, hz⟩

theorem rk_sub_le_gap {L : Type*} [Lattice L] [Ranked L] (x y : L) :
    rk x - rk y ≤ gap x y :=
  sub_le_sub_left (rk_mono inf_le_right) _

variable {I : Type} {u : Ultrafilter I} {L : I → Type}
  [∀ i, Lattice (L i)] [∀ i, Ranked (L i)] {o X Y Z W : ∀ i, L i}

/-- Asymptotic comparison. No boundedness needed. -/
def Under (u : Ultrafilter I) (X Y : ∀ i, L i) : Prop :=
  Tendsto (fun i => gap (X i) (Y i)) u (𝓝 0)

theorem Under.of_le (h : ∀ i, X i ≤ Y i) : Under u X Y :=
  tendsto_const_nhds.congr fun i => (gap_eq_zero.mpr (h i)).symm

theorem Under.refl : Under u X X := of_le fun _ => le_rfl


theorem Under.bound {b : I → ℝ} (hb : Tendsto b u (𝓝 0))
    (hle : ∀ i, gap (X i) (Y i) ≤ b i) : Under u X Y :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => gap_nonneg ..) hle

theorem Under.add (hx : Under u X Z) (hy : Under u Y W) :
    Tendsto (fun i => gap (X i) (Z i) + gap (Y i) (W i)) u (𝓝 0) :=
  zero_add (0 : ℝ) ▸ Tendsto.add hx hy

theorem Under.trans (hx : Under u X Y) (hy : Under u Y Z) : Under u X Z :=
  bound (hx.add hy) fun _ => gap_triangle ..

theorem Under.sup (hx : Under u X Z) (hy : Under u Y W) : Under u (fun i => X i ⊔ Y i)
    (fun i => Z i ⊔ W i) :=
  bound (hx.add hy) fun _ =>
    (le_add_of_nonneg_right (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..)

theorem Under.inf (hx : Under u X Z) (hy : Under u Y W) : Under u (fun i => X i ⊓ Y i)
    (fun i => Z i ⊓ W i) :=
  bound (hx.add hy) fun _ =>
    (le_add_of_nonneg_left (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..)

theorem Under.img (hx : Under u X Z) (hy : Under u Y W) (F : ∀ i, Clip (L i)) :
    Under u (fun i => (F i).img (X i) (Y i)) (fun i => (F i).img (Z i) (W i)) :=
  bound (hx.add hy) fun _ => Clip.gap_img_le ..


theorem Under.pre (hx : Under u X Z) (hy : Under u Y W) (F : ∀ i, Clip (L i)) :
    Under u (fun i => (F i).pre (X i) (Y i)) (fun i => (F i).pre (Z i) (W i)) :=
  bound (hx.add hy) fun _ => Clip.gap_pre_le ..

variable [∀ i, Window (L i)]

theorem Under.rolls (h : Under u X Y) (a) : Under u (fun i => roll a (X i))
    (fun i => roll a (Y i)) :=
  Tendsto.congr (fun _ => (gap_roll ..).symm) h

theorem Under.blends (hx : Under u X Z) (hy : Under u Y W) (t : Fraction) :
    Under u (fun i => blend t (X i) (Y i)) (fun i => blend t (Z i) (W i)) := by
  have h := (Tendsto.const_mul (1-t.val) hx).add (Tendsto.const_mul t.val hy)
  rw [mul_zero, mul_zero, add_zero] at h
  exact bound h fun _ => gap_blend_le ..

/-- Finite relative shift distortion (up to vanishing gap). -/
def FiniteShift (u : Ultrafilter I) (o X : ∀ i, L i) : Prop :=
  (∃ a, Under u (fun i => roll a (o i)) X) ∧ (∃ a, Under u X (fun i => roll a (o i)))

theorem FiniteShift.refl : FiniteShift u o o :=
  ⟨⟨0, by simpa using (Under.refl (u := u) (X := o))⟩,
    ⟨0, by simpa using (Under.refl (u := u) (X := o))⟩⟩


theorem FiniteShift.rolls (h : FiniteShift u o X) (a) :
    FiniteShift u o (fun i => roll a (X i)) := by
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := h
  exact ⟨⟨a+b, by simpa only [roll_roll] using hb.rolls a⟩,
    ⟨a+c, by simpa only [roll_roll] using hc.rolls a⟩⟩

theorem FiniteShift.mono (x : FiniteShift u o X) (y : FiniteShift u o Y)
    (h : Under u X Z) (k : Under u Z Y) : FiniteShift u o Z :=
  ⟨x.1.imp (fun _ t => t.trans h), y.2.imp (fun _ => k.trans)⟩

theorem FiniteShift.sup (x : FiniteShift u o X) (y : FiniteShift u o Y) :
    FiniteShift u o (fun i => X i ⊔ Y i) := by
  refine ⟨x.1.imp (fun _ t => t.trans (.of_le fun _ => le_sup_left)), ?_⟩
  obtain ⟨a, ha⟩ := x.2
  obtain ⟨b, hb⟩ := y.2
  exact ⟨max a b, (ha.sup hb).trans (.of_le fun _ =>
    sup_le (roll_mono (le_max_left ..) _) (roll_mono (le_max_right ..) _))⟩

theorem FiniteShift.inf (x : FiniteShift u o X) (y : FiniteShift u o Y) :
    FiniteShift u o (fun i => X i ⊓ Y i) := by
  refine ⟨?_, x.2.imp fun _ t => Under.trans (.of_le fun _ => inf_le_left) t⟩
  obtain ⟨a, ha⟩ := x.1
  obtain ⟨b, hb⟩ := y.1
  exact ⟨min a b, Under.trans (.of_le fun _ =>
    le_inf (roll_mono (min_le_left ..) _) (roll_mono (min_le_right ..) _)) (ha.inf hb)⟩

theorem FiniteShift.blends (x : FiniteShift u o X) (y : FiniteShift u o Y) (t) :
    FiniteShift u o (fun i => blend t (X i) (Y i)) :=
  (x.inf y).mono (x.sup y)
    (.of_le fun _ => (blend_self t _).symm.trans_le (blend_mono t inf_le_left inf_le_right))
    (.of_le fun _ => (blend_mono t le_sup_left le_sup_right).trans_eq (blend_self t _))

theorem FiniteShift.rank (x : FiniteShift u o X) :
    Tendsto (fun i => rk (X i) - rk (o i)) u (𝓝 (limUnder u fun i => rk (X i) - rk (o i))) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := x
  apply tendsto_lim (a := a-1) (b := b+1)
  · filter_upwards [Tendsto.eventually ha (ge_mem_nhds zero_lt_one)] with i hi
    have h := (rk_sub_le_gap ..).trans hi
    rw [rk_roll] at h
    linarith only [h]
  · filter_upwards [Tendsto.eventually hb (ge_mem_nhds zero_lt_one)] with i hi
    have h := (rk_sub_le_gap ..).trans hi
    rw [rk_roll] at h
    linarith only [h]

def finiteShifts (u : Ultrafilter I) (o : ∀ i, L i) : Sublattice (∀ i, L i) where
  carrier := Set.ofPred (FiniteShift u o)
  supClosed' := by intro _ hx _ hy; exact FiniteShift.sup hx hy
  infClosed' := by intro _ hx _ hy; exact FiniteShift.inf hx hy


def rankFn (u : Ultrafilter I) (o : ∀ i, L i) : RankFn (finiteShifts u o) where
  toFun x := limUnder u fun i => rk (x.val i) - rk (o i)
  monotone' := by
    intro x y h
    exact le_of_tendsto_of_tendsto' (FiniteShift.rank x.property) (FiniteShift.rank y.property)
      fun i => sub_le_sub_right (rk_mono (h i)) _
  modular' x y := by
    refine tendsto_nhds_unique ((FiniteShift.rank (x ⊔ y).property).add
      (FiniteShift.rank (x ⊓ y).property)) ?_
    apply ((FiniteShift.rank x.property).add (FiniteShift.rank y.property)).congr
    intro i
    change _ = rk (x.val i ⊔ y.val i) - rk (o i) + (rk (x.val i ⊓ y.val i) - rk (o i))
    linarith [rk_sup_add_rk_inf (x.val i) (y.val i)]

/-- Pointed ultralimit. -/
def Space (u : Ultrafilter I) (o : ∀ i, L i) := (rankFn u o).Quot

instance : Lattice (Space u o) := inferInstanceAs (Lattice (rankFn u o).Quot)
instance : Ranked (Space u o) := inferInstanceAs (Ranked (rankFn u o).Quot)

/-- Representatives. -/
def Obs (x : Space u o) (X : ∀ i, L i) : Prop :=
  ∃ h : FiniteShift u o X, x = (rankFn u o).mk ⟨X,h⟩

variable {x y : Space u o}

theorem Obs.finite (hx : Obs x X) : FiniteShift u o X := hx.choose

theorem Obs.rank (hx : Obs x X) :
    Tendsto (fun i => rk (X i) - rk (o i)) u (𝓝 (rk x)) := by
  obtain ⟨h,rfl⟩ := hx
  exact h.rank


theorem FiniteShift.exists_obs (h : FiniteShift u o X) : ∃ x : Space u o, Obs x X :=
  ⟨_, h, rfl⟩

theorem Space.obs (x : Space u o) : ∃ X, Obs x X := by
  obtain ⟨X,h⟩ := (rankFn u o).mk_surjective x
  exact ⟨X.val, X.property, h.symm⟩

def base (u : Ultrafilter I) (o : ∀ i, L i) : Space u o :=
  (rankFn u o).mk ⟨o, FiniteShift.refl⟩

theorem obs_base (u : Ultrafilter I) (o : ∀ i, L i) : Obs (base u o) o :=
  ⟨FiniteShift.refl, rfl⟩

theorem Obs.sup (hx : Obs x X) (hy : Obs y Y) :
    Obs (x ⊔ y) (fun i => X i ⊔ Y i) := by
  obtain ⟨h,rfl⟩ := hx
  obtain ⟨k,rfl⟩ := hy
  exact ⟨h.sup k, ((rankFn u o).mk_sup ⟨X,h⟩ ⟨Y,k⟩).symm⟩

theorem Obs.inf (hx : Obs x X) (hy : Obs y Y) :
    Obs (x ⊓ y) (fun i => X i ⊓ Y i) := by
  obtain ⟨h,rfl⟩ := hx
  obtain ⟨k,rfl⟩ := hy
  exact ⟨h.inf k, ((rankFn u o).mk_inf ⟨X,h⟩ ⟨Y,k⟩).symm⟩

theorem Obs.gaps (hx : Obs x X) (hy : Obs y Y) :
    Tendsto (fun i => gap (X i) (Y i)) u (𝓝 (gap x y)) :=

  (hx.rank.sub (hx.inf hy).rank).congr fun _ => sub_sub_sub_cancel_right ..

theorem Obs.le_iff (hx : Obs x X) (hy : Obs y Y) : x ≤ y ↔ Under u X Y := by
  rw [← gap_eq_zero]
  unfold Under
  exact ⟨fun h => h ▸ hx.gaps hy, fun h => tendsto_nhds_unique (hx.gaps hy) h⟩

theorem Obs.mono (hx : Obs x X) (hy : Obs y Y) (h : ∀ i, X i ≤ Y i) : x ≤ y :=
  (hx.le_iff hy).mpr (.of_le h)

theorem Obs.uniq (hx : Obs x X) (hy : Obs y X) : x = y :=
  le_antisymm (hx.mono hy fun _ => le_rfl) (hy.mono hx fun _ => le_rfl)

theorem Obs.eq (hx : Obs x X) (hy : Obs y Y) (h : ∀ i, X i = Y i) : x = y :=
  hx.uniq (funext h ▸ hy)

theorem Obs.change (hx : Obs x X) (h : Under u X Y) (k : Under u Y X) :
    Obs x Y := by
  obtain ⟨y,hy⟩ := (hx.finite.mono hx.finite h k).exists_obs
  rw [le_antisymm ((hx.le_iff hy).mpr h) ((hy.le_iff hx).mpr k)]
  exact hy

/-- Use only for sequences known to live in-window! -/
def point (u : Ultrafilter I) (o X : ∀ i, L i) : Space u o :=
  open Classical in if h : FiniteShift u o X then h.exists_obs.choose else base u o

theorem obs_point (h : FiniteShift u o X) : Obs (point u o X) X := by
  rw [point, dite_eq_left h]
  exact h.exists_obs.choose_spec

def Space.rep (x : Space u o) := x.obs.choose
theorem rep (x : Space u o) : Obs x x.rep := x.obs.choose_spec


theorem Obs.under (hx : Obs x X) (hy : Obs x Y) : Under u X Y :=
  (hx.le_iff hy).mp le_rfl

def shift (a : ℝ) (x : Space u o) := point u o fun i => roll a (x.rep i)
def mix (t : Fraction) (x y : Space u o) := point u o fun i => blend t (x.rep i) (y.rep i)

theorem Obs.shift (hx : Obs x X) (a) : Obs (shift a x) (fun i => roll a (X i)) :=
  (obs_point ((rep x).finite.rolls a)).change (((rep x).under hx).rolls a)
    ((hx.under (rep x)).rolls a)

theorem Obs.mix (hx : Obs x X) (hy : Obs y Y) (t) :
    Obs (mix t x y) (fun i => blend t (X i) (Y i)) :=
  (obs_point ((rep x).finite.blends (rep y).finite t)).change
    (((rep x).under hx).blends ((rep y).under hy) t)
    ((hx.under (rep x)).blends (hy.under (rep y)) t)

def shiftIso (a : ℝ) : Space u o ≃o Space u o where
  toFun := shift a
  invFun := shift (-a)
  left_inv x := (((rep x).shift a).shift (-a)).eq (rep x) fun _ => by simp
  right_inv x := (((rep x).shift (-a)).shift a).eq (rep x) fun _ => by simp
  map_rel_iff' := by
    intro x y
    change shift a x ≤ shift a y ↔ x ≤ y
    rw [((rep x).shift a).le_iff ((rep y).shift a), (rep x).le_iff (rep y)]
    simp [Under]

instance : Window (Space u o) where
  roll := shiftIso
  roll_zero x := ((rep x).shift 0).eq (rep x) fun _ => roll_zero _

  roll_roll a b x := (((rep x).shift b).shift a).eq ((rep x).shift _) fun _ => roll_roll ..
  roll_mono _ _ h x := ((rep x).shift _).mono ((rep x).shift _) fun _ => roll_mono h _
  rk_roll a x := by
    refine tendsto_nhds_unique ((rep x).shift a).rank ?_
    exact ((rep x).rank.add_const a).congr fun _ => by rw [rk_roll]; ring
  reach x y := by
    obtain ⟨a, ha⟩ := (rep x).finite.2
    obtain ⟨b, hb⟩ := (rep y).finite.1
    refine ⟨a-b, ((rep x).le_iff ((rep y).shift _)).mpr (ha.trans ?_)⟩
    simpa using hb.rolls (a-b)
  blend := mix
  blend_self t x := ((rep x).mix (rep x) t).eq (rep x) fun _ => blend_self ..
  blend_mono := by
    intro t x x' y y' h k
    exact (((rep x).mix (rep y) t).le_iff ((rep x').mix (rep y') t)).mpr
      ((((rep x).le_iff (rep x')).mp h).blends (((rep y).le_iff (rep y')).mp k) t)
  blend_roll t a b x y := (((rep x).shift a).mix ((rep y).shift b) t).eq
    (((rep x).mix (rep y) t).shift _) fun _ => blend_roll ..
  rk_blend t x y := by
    refine tendsto_nhds_unique ((rep x).mix (rep y) t).rank ?_
    apply (((rep x).rank.const_mul _).add ((rep y).rank.const_mul _)).congr
    intro i
    rw [rk_blend]
    ring


theorem Obs.rolls (hx : Obs x X) (a) : Obs (roll a x) (fun i => roll a (X i)) := hx.shift a

theorem Obs.blends (hx : Obs x X) (hy : Obs y Y) (t) :
    Obs (blend t x y) (fun i => blend t (X i) (Y i)) := hx.mix hy t

@[simp] theorem rk_base : rk (base u o) = 0 := by
  refine tendsto_nhds_unique (obs_base u o).rank ?_
  simpa only [sub_self] using (tendsto_const_nhds (x := (0:ℝ)) (f := u.toFilter))

variable (F : ∀ i, Clip (L i))

def iimg (x y : Space u o) := point u o fun i => (F i).img (x.rep i) (y.rep i)
def ipre (x y : Space u o) := point u o fun i => (F i).pre (x.rep i) (y.rep i)

-- F explicit last vs first dot usage
theorem Obs.iimg (hx : Obs x X) (hy : Obs y Y) :
    Obs (iimg F x y) (fun i => (F i).img (X i) (Y i)) :=
  (obs_point ((rep y).finite.mono ((rep x).finite.sup (rep y).finite)
    (.of_le fun i => (F i).le_img ..) (.of_le fun i => (F i).img_le ..))).change
      (((rep x).under hx).img ((rep y).under hy) F)
      ((hx.under (rep x)).img (hy.under (rep y)) F)


theorem Obs.ipre (hx : Obs x X) (hy : Obs y Y) :
    Obs (ipre F x y) (fun i => (F i).pre (X i) (Y i)) :=
  (obs_point (((rep x).finite.inf (rep y).finite).mono (rep y).finite
    (.of_le fun i => (F i).le_pre ..) (.of_le fun i => (F i).pre_le ..))).change
      (((rep x).under hx).pre ((rep y).under hy) F)
      ((hx.under (rep x)).pre (hy.under (rep y)) F)

variable {F}

def clip (u : Ultrafilter I) (o : ∀ i, L i) (F : ∀ i, Clip (L i)) : Clip (Space u o) where
  img := iimg F
  pre := ipre F
  le_img x a := (rep a).mono ((rep x).iimg F (rep a)) fun _ => Clip.le_img ..
  img_le x a := ((rep x).iimg F (rep a)).mono ((rep x).sup (rep a)) fun _ => Clip.img_le ..
  pre_le x b := ((rep x).ipre F (rep b)).mono (rep b) fun _ => Clip.pre_le ..
  le_pre x b := ((rep x).inf (rep b)).mono ((rep x).ipre F (rep b)) fun _ => Clip.le_pre ..
  adj := by
    intro x y a b ha hb _
    rw [← inf_eq_left.mpr ha, ← sup_eq_right.mpr hb]
    refine tendsto_nhds_unique (((rep x).iimg F ((rep a).inf (rep y))).gaps (rep y)) ?_
    apply ((rep x).gaps ((rep y).ipre F ((rep x).sup (rep b)))).congr
    exact fun _ => (Clip.gap_img _ inf_le_right le_sup_left).symm


theorem Obs.img (hx : Obs x X) (hy : Obs y Y) (F : ∀ i, Clip (L i)) :
    Obs ((clip u o F).img x y) (fun i => (F i).img (X i) (Y i)) :=
  hx.iimg F hy

theorem Obs.pre (hx : Obs x X) (hy : Obs y Y) (F : ∀ i, Clip (L i)) :
    Obs ((clip u o F).pre x y) (fun i => (F i).pre (X i) (Y i)) :=
  hx.ipre F hy

theorem Obs.pay (hx : Obs x X) (F : ∀ i, Clip (L i)) (t) :
    Tendsto (fun i => (F i).pay (X i) t) u (𝓝 ((clip u o F).pay x t)) :=
  ((hx.rolls t).img hx F).gaps hx

theorem stationary (h : ∀ i, (F i).Stationary) : (clip u o F).Stationary where
  img_roll t x y := (((rep x).rolls t).img ((rep y).rolls t) F).eq
    (((rep x).img (rep y) F).rolls t) fun i => (h i).img_roll ..
  pre_roll t x y := (((rep x).rolls t).pre ((rep y).rolls t) F).eq
    (((rep x).pre (rep y) F).rolls t) fun i => (h i).pre_roll ..

theorem clip_one : clip u o (fun _ => 1) = 1 :=
  Clip.ext _ _ fun x y => ((rep x).img (rep y) _).uniq ((rep x).sup (rep y))

theorem clip_mul (F G : ∀ i, Clip (L i)) :
    clip u o (fun i => F i * G i) = clip u o F * clip u o G :=
  Clip.ext _ _ fun x y => ((rep x).img (rep y) _).uniq (((rep x).img (rep y) G).img (rep y) F)

end UL
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
