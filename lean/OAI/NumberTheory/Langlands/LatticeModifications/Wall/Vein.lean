module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lace
public import OAI.NumberTheory.Langlands.AG.ChartedDefs

/-!
# One signature source

The order here is such that signatures can only decrease upon
specialization. Each attainable signature has an invariant determinant
section, on the locus where the signature is at most the given one,
with zero set given exactly by the smaller signatures. The calibrated
classes of all these sections are restrictions of one rational class.

This file also defines a way to combine signature sources, using a common
linearized stratification.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

section
variable {k : Type} [CommRing k] {X Y : Space k}

structure Vein (G : GD X) (β : Type*) [PartialOrder β] where
  sig : X.Pt → β
  horiz : EPicR G
  stamp (b : β) (hb : b ∈ Set.range sig) :
    Notch (G.restrict (X.red {x | sig x ≤ b}).ι)

namespace Vein

variable {G : GD X} {H : GD Y} {β : Type*} [PartialOrder β] (v : Vein G β)

abbrev lower (b : β) : Set X.Pt := {x | v.sig x ≤ b}

structure Valid : Prop where
  rational : RealCoeff.Rational v.horiz
  finite : (Set.range v.sig).Finite
  closed (b) (hb : b ∈ Set.range v.sig) : IsClosed (v.lower b)
  stable (b) (hb : b ∈ Set.range v.sig) : G.Stable (v.lower b)
  valid (b hb) : (v.stamp b hb).Valid
  cls (b hb) : (v.stamp b hb).cls = EPicR.pull (G.restrictMap _) v.horiz
  nonvanishing (b hb) : (v.stamp b hb).sec.nonvanishing =
    ptMap (X.red (v.lower b)).ι ⁻¹' {x | v.sig x = b}

/-- Price at an arc: the calibrated valuation on the stratum of
the generic point. -/
def pay (A : ValEnv k) (x : X A.R) : ℝ := by
  classical
  exact if h : (X.red (v.lower (v.sig (point x ⊥)))).mem x
    then (v.stamp _ (Set.mem_range_self ..)).price A ⟨x,h⟩ else 0

lemma pay_eq (A : ValEnv k) (x : X A.R) (b hb)
    (x' : (X.red (v.lower b)).space A.R)
    (eq : (X.red (v.lower b)).ι.app x' = x) (hs : v.sig (point x ⊥) = b) :
    v.pay A x = (v.stamp b hb).price A x' := by
  subst b
  have h := x'.property
  have h' : (X.red (v.lower (v.sig (point x ⊥)))).mem x := by
    change (X.red (v.lower (v.sig (point x ⊥)))).mem ((X.red _).ι.app x') at h
    rw [eq] at h; exact h
  rw [pay, dite_eq_left h']
  exact congrArg _ (Subtype.ext eq.symm)

variable {v}

lemma Valid.mem {b : β} (h : v.Valid) (A : ValEnv k) (x : X A.R) (hs : v.sig (point x ⊥) = b) :
    (X.red (v.lower b)).mem x :=
  Tine.mem_red (h.closed b ⟨_,hs⟩) A x hs.le

lemma Valid.pay_nonneg (h : v.Valid) (A : ValEnv k) (x : X A.R) : 0 ≤ v.pay A x := by
  rw [v.pay_eq A x _ (Set.mem_range_self ..) ⟨x,h.mem A x rfl⟩ rfl rfl]
  apply (h.valid ..).price_nonneg
  rw [h.nonvanishing]
  exact Set.mem_ofPred.mpr rfl

variable {f : Y ⟶ X}

def pull (v : Vein G β) (F : GD.Map H G f) : Vein H β where
  sig y := v.sig (ptMap f y)
  horiz := EPicR.pull F v.horiz
  stamp b hb := (v.stamp b (Set.range_comp_subset_range _ _ hb)).pull
    (Tine.restrictMap (s := {y | v.sig (ptMap f y) ≤ b}) (t := v.lower b) F fun _ h ↦ h)

set_option backward.isDefEq.respectTransparency.types false in
lemma Valid.pull (h : v.Valid) (F : GD.Map H G f) : (v.pull F).Valid where
  rational := h.rational.map _
  finite := h.finite.subset (Set.range_comp_subset_range (ptMap f) v.sig)
  closed b hb := (h.closed b (Set.range_comp_subset_range _ _ hb)).preimage (continuous_ptMap f)
  stable b hb := (h.stable b (Set.range_comp_subset_range _ _ hb)).preimage F
  valid _ _ := (h.valid ..).pull _
  cls b hb := by
    unfold Vein.pull
    dsimp only
    rw [Notch.cls_pull, h.cls, Tine.restrict_pull]
  nonvanishing b hb := by
    unfold Vein.pull
    dsimp only
    rw [Notch.nonvanishing_pull, h.nonvanishing]
    ext
    simp only [Set.mem_preimage, Tine.restrict_pt]
    rfl

lemma Valid.pay_pull (h : v.Valid) (F : GD.Map H G f) (A : ValEnv k) (y : Y A.R) :
    (v.pull F).pay A y = v.pay A (f.app y) := by
  rw [(v.pull F).pay_eq A y _ (Set.mem_range_self ..) ⟨y,(h.pull F).mem A y rfl⟩ rfl rfl]
  unfold Vein.pull
  dsimp only
  erw [Notch.price_pull]
  exact (v.pay_eq A (f.app y) _ _ _ rfl rfl).symm

end Vein

/-! ### Aggregation -/

structure VeinMix (G : GD X) (A : Type*) (β : A → Type*) [∀ a, PartialOrder (β a)] (V I : Type*) where
  vein (a : A) : Vein G (β a)
  idx : X.Pt → I
  coeff : V → A → ℝ

namespace VeinMix
variable {A : Type*} {β : A → Type*} [∀ a, PartialOrder (β a)]
  {V I : Type*} [LinearOrder I] {G : GD X}

structure Valid (m : VeinMix G A β V I) : Prop where
  vein (a) : (m.vein a).Valid
  pos (v a) : 0 < m.coeff v a
  rat (v a) : ∃ q : ℚ, m.coeff v a = q
  surj : Function.Surjective m.idx
  mono {x y} : (∀ a, (m.vein a).sig x ≤ (m.vein a).sig y) → m.idx y ≤ m.idx x
  same {x y} : m.idx x = m.idx y → ∀ a, (m.vein a).sig x = (m.vein a).sig y

structure Agrees [Fintype A] (m : VeinMix G A β V I) (l : Lace G V I) : Prop where
  band (i) : l.band i = {x | i ≤ m.idx x}
  horiz (v) : l.horiz v = ∑ a, m.coeff v a • (m.vein a).horiz
  price (v i) (R : ValEnv k) (x) :
    m.idx (point ((X.red (l.band i)).ι.app x) ⊥) = i →
    (l.stamp v i).price R x =
      ∑ a, m.coeff v a * (m.vein a).pay R ((X.red (l.band i)).ι.app x)

end VeinMix
end

def VeinMixLaw : Prop :=
  ∀ {k : Type} [Field k] {X : Space k} {G : GD X},
    Charted X → Charted G.arr →
    ∀ {A : Type} [Fintype A] {β : A → Type} [∀ a, PartialOrder (β a)]
      {V I : Type} [LinearOrder I] {m : VeinMix G A β V I},
      m.Valid → ∃ l, l.Valid ∧ m.Agrees l

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
