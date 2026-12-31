module

public import OAI.NumberTheory.Langlands.LatticeModifications.VTip
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.EnergyCrop

/-!
# The output: a print

A disjoint family of vertically backed tips at one stage.
`Award` is the energy income guarantee.
`top` gives a common baseline target in the hall; it is *not*
required to be backed, and one may add a scalar markup before
taking its shares for auction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm

open AG Insertion
variable {R : Roster} {S : Shape R} {O : Layer S}

structure Print (Y : Farm O) (K : Type*) where
  top : VDivR Y.param
  tip : K → Tip (VDivR Y.param)

variable {Y : Farm O} {K : Type*}

namespace Print

variable (p : Y.Print K)

def region (k : K) : Set Y.param.Touch :=
  {z | ¬ ((p.tip k).map z.eval).Flat}

def hall : Set Y.param.Touch := ⋃ k, p.region k

structure Valid (κ : ℝ) (L : EPicR Y.special.gd) (cap : VDivR Y.param) : Prop where
  backs (k) : Y.VTip (p.tip k) κ L cap
  excl {k l z} : z ∈ p.region k → z ∈ p.region l → k = l

def Award [Fintype K] (κ : ℝ) (C : Y.Crop) (L : EPicR Y.special.gd) (v : ℝ) : Prop :=
  ∀ (t δ : ℝ), 0 ≤ t → 0 ≤ δ → 0 ≤ 1 - δ - δ^2 →
    δ * (t * κ) * (1 - δ - δ^2)^C.dim * v ≤
      ∑ k, C.delta t L ((p.tip k).lower δ) ((p.tip k).upper δ)

def augment (d : VDivR Y.param) : Y.Print K :=
  ⟨d + p.top, fun k => (p.tip k).augment d⟩

lemma top_augment (d) : (p.augment d).top = d + p.top := rfl

lemma tip_augment (d k) : (p.augment d).tip k = (p.tip k).augment d := rfl

lemma region_augment (d k) : (p.augment d).region k = p.region k := by
  simp [region,tip_augment,Tip.Flat,Tip.augment,Tip.map]

lemma hall_augment (d) : (p.augment d).hall = p.hall := by simp [hall,region_augment]

variable {p} {κ : ℝ} {L : EPicR Y.special.gd} {cap cap' : VDivR Y.param}

lemma Valid.mono_cap (h : p.Valid κ L cap) (e : ∀ z : Y.param.Touch, z.eval cap ≤ z.eval cap') :
    p.Valid κ L cap' :=
  ⟨fun k => (h.backs k).mono_cap e,h.excl⟩

lemma Valid.augment (h : p.Valid κ L cap) {d}
    (hd : ∀ z : Y.param.Touch, 0 ≤ z.eval d) :
    (p.augment d).Valid κ (Y.cl d + L) (d + cap) :=
  ⟨fun k => (h.backs k).augment hd, by intros k l z; rw [region_augment,region_augment]; exact h.excl⟩

variable [Fintype K] {C : Y.Crop} {v v' : ℝ}

lemma Award.mono (h : p.Award κ C L v) (hκ : 0 ≤ κ) (e : v' ≤ v) :
    p.Award κ C L v' :=
  fun _ _ ht hd h' =>
    (mul_le_mul_of_nonneg_left e (mul_nonneg (mul_nonneg hd (mul_nonneg ht hκ))
      (pow_nonneg h' _))).trans (h _ _ ht hd h')

end Print

lemma Crop.delta_shift (C : Y.Crop) (t L d a b) :
    C.delta t (Y.cl d + L) (d+a) (d+b) = C.delta t L a b := by
  simp [delta]

lemma Print.Award.augment [Fintype K] {p : Y.Print K} {κ C L v}
    (h : p.Award κ C L v) (d : VDivR Y.param) :
    (p.augment d).Award κ C (Y.cl d + L) v := by
  intro t δ ht hp h'
  simp only [tip_augment,Tip.lower_augment,Tip.upper_augment,Crop.delta_shift]
  exact h _ _ ht hp h'

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
