module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Controller.ControllerLimit
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.BoxBasic
public import OAI.NumberTheory.Langlands.Pivot
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.CapMetric
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.SplitTest

/-!
# Average laws and exact thermal identities
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Lab

variable {H : Geo finiteKit} {T : ℝ}

section

variable (A : ALab finiteKit) (x : State H A.lab)

lemma average_eq {y : State H A.lab} (h : High (.reg A) y T)
    (min : ∀ z, High (.reg A) z T → dist x y ≤ dist x z) :
    average A T x = y :=
  (proj_average A T x).unique (isGeoProj_of_min (convex_high A T) h min)

lemma average_self (h : High (.reg A) x T) :
    average A T x = x :=
  average_eq A x h fun _ _ => (dist_self x).trans_le dist_nonneg

lemma lon_average (T : ℝ) :
    lon (average A T x) ≤ lon x := by
  let y := average A T x
  have hp := proj_average A T x
  have hg : High (.reg A) (warm y (-1)) T :=
    ((high_average A T x).warm (-1)).mono (by linarith)
  have := hp.obtuse _ hg
  rw [dist_comm x (warm _ _), dist_comm _ (warm _ _), dist_warm_self_sq,
    dist_warm_sq, dist_comm y x] at this
  change lon y ≤ lon x
  linarith

lemma dist_average_zero (ht : 0 ≤ T) :
    dist (average A T x) 0 ≤ dist x 0 := by
  rw [← anchor_zero]
  exact (proj_average A T x).dist_le (isGeoProj_self (high_anchor _ _ ht))

lemma average_dilate [IsCone H] {r : ℝ} (hr : 0 ≤ r) :
    average A (r*T) (dilate r x) = dilate r (average A T x) := by
  refine average_eq _ _ ((high_average A T x).dilate hr) ?_
  intro z hz
  rcases hr.eq_or_lt with he | h
  · subst r
    simp
  rw [dist_dilate _ _ hr, ← mul_le_mul_iff_right₀ (inv_pos.mpr h),
    inv_mul_cancel_left₀ h.ne', ← dist_dilate _ _ (inv_pos.mpr h).le,
    dilate_dilate _ (inv_pos.mpr h).le hr, inv_mul_cancel₀ h.ne', one_dilate]
  have hd := hz.dilate (inv_pos.mpr h).le
  rw [inv_mul_cancel_left₀ h.ne'] at hd
  exact (proj_average A T x).min hd

lemma average_push (B : ALab finiteKit) (e : Gate A.lab B.lab)
    (add : ∀ a b : A, e (a+b) = (e a : B) + e b) :
    average B T (push e x) = push e (average A T x) := by
  have ad (a b : B) : e.symm (a+b) = (e.symm a : A) + e.symm b :=
    e.injective (by rw [add]; simp)
  refine average_eq _ _ ((high_average A T x).push_add B e add) ?_
  intro z hz
  rw [dist_push, ← dist_push e.symm (push e _) z, push_symm_push]
  exact (proj_average A T x).min (hz.push_add A e.symm ad)

variable [Split H]

lemma average_tens (B : ALab finiteKit) (y : State H B.lab) :
    average (A.prod B) T (x ⊗ₑ y) = average A T x ⊗ₑ average B T y := by
  refine average_eq _ _ ((high_average A T x).prod (high_average B T y)) ?_
  intro z hz
  have h := splitRetraction_split H
  have hx := h.high_fst (hz.of_map ((Shift.reg A).onFst B.lab)
    ⟨fun a => (a,0),True.intro⟩ (fun b _ => Prod.ext rfl (add_zero _)))
  have hy := h.high_snd (hz.of_map ((Shift.reg B).onSnd A.lab)
    ⟨fun b => (0,b),True.intro⟩ (fun a _ => Prod.ext (add_zero _) rfl))
  have k := dist_splitProj_le (x ⊗ₑ y) z
  rw [splitProj_tens] at k
  refine le_trans (le_of_sq_le_sq ?_ dist_nonneg) k
  rw [dist_tens_sq, splitProj, dist_tens_sq]
  exact add_le_add
    (pow_le_pow_left₀ dist_nonneg ((proj_average A T x).min hx) _)
    (pow_le_pow_left₀ dist_nonneg ((proj_average B T y).min hy) _)

lemma low_average [Control H] {s : ℝ} (hx : LowAll x s) (hs : s ≤ T) :
    LowAll (average A T x) s := by
  intro B f
  refine Low.of_tendsto (Controller.tendsto_split A T x) tendsto_const_nhds
    (Filter.Eventually.of_forall fun C => ?_)
  refine (splitRetraction_split H).low_snd f ?_
  let g := f.comp (.snd C A.lab)
  change Controller.center A T x C ∈ {y | Low B g y s}
  refine (Controller.shell A T x C).mem
    (fun _ hz _ hw _ _ _ => Low.interp hz hw _) ?_ (fun i => ?_)
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact ((((lowAll_anchor H C T).mono hs).tens hx).push _) _ _

end

lemma average_tensPi [Split H] {ι : Type*} [inst : Fintype ι]
    {B : ALab finiteKit} {A : ι → ALab finiteKit} {p}
    (hp : Parts.IsAdd B A p) (x : ∀ i, State H (A i).lab) :
    average B T (tensPi p x) = tensPi p (fun i => average (A i) T (x i)) := by
  classical
  induction ι, inst using pivot_induction generalizing B with
  | empty => exact state_unique p.subsingleton ..
  | pivot ι i ih =>
    obtain ⟨C,q,e,r,hq,add⟩ := hp.pivot i
    apply push_injective e
    rw [← average_push _ _ _ _ add]
    erw [r.tens, r.tens, average_tens, ih hq]

@[expose] section
noncomputable section

namespace Cell

variable (c : Cell)

abbrev hot : Lab finiteKit := .ofFinite c.Bin
abbrev cold : Lab finiteKit := .ofFinite c.Depth

/-- Bin-reading state. -/
def pre (H : Geo finiteKit) (T : ℝ) :=
  push c.read.symm (anchor H _ T ⊗ₑ 0)

lemma thermal_eq : c.thermal H T = average c.noise T (c.pre H T) := rfl

lemma caps_thermal [Split H] [Control H] (h : 0 ≤ T) :
    Caps c.noise (c.thermal H T) 0 T := by
  rw [thermal_eq]
  have l : LowAll (c.pre H T) 0 :=
    (((lowAll_anchor _ _ _).mono h).tens (lowAll_zero _ _)).push _
  exact ⟨h,low_average _ _ l h _ _,high_average ..⟩

end Cell

namespace Box

variable {ι : Type} [Fintype ι] (b : Box ι)

abbrev hot : Lab finiteKit := .ofFinite b.Bin
abbrev cold : Lab finiteKit := .ofFinite b.Depth

def read : Gate b.noise.lab (b.hot.prod b.cold) :=
  ⟨b.split,True.intro⟩

def pre (H : Geo finiteKit) (T : ℝ) :=
  push b.read.symm (anchor H _ T ⊗ₑ 0)

lemma pre_tile {I : Type*} (f : I → b.Noise) :
    tile f (b.pre H T) =
      tile (fun i => b.bin (f i)) (anchor H b.hot T) *
      tile (fun i => b.slot (f i)) (0 : State H b.cold) := by
  rw [pre,tile_push]
  rfl

lemma pre_tensPi :
    b.pre H T = tensPi (.fpi fun i => (b i).noise.lab) (fun i => (b i).pre H T) := by
  rw [← tile_id_eq, pre_tile, tile_id_tensPi]
  erw [← tensPi_anchor (.fpi fun i => (b i).hot), ← tensPi_zero (.fpi fun i => (b i).cold)]
  rw [tile_tensPi, tile_tensPi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Cell.pre,tile_push]
  rfl

lemma thermal_eq [Split H] :
    b.thermal H T = average b.noise T (b.pre H T) := by
  rw [pre_tensPi]
  exact (average_tensPi (Parts.isAdd_fpi (fun i => (b i).noise)) _).symm

lemma caps_thermal [Split H] [Control H] (h : 0 ≤ T) :
    Caps b.noise (b.thermal H T) 0 T :=
  caps_tensPi (Parts.isAdd_fpi (fun i => (b i).noise)) h fun _ => Cell.caps_thermal _ h

lemma thermal_mul [Split H] [IsCone H] {r : ℝ} (hr : 0 ≤ r) :
    b.thermal H (r*T) = dilate r (b.thermal H T) := by
  rw [thermal_eq, thermal_eq, ← average_dilate _ _ hr, pre, pre, ← push_dilate,
    dilate_tens, dilate_anchor _ _ _ hr, dilate_zero]

end Box
end
end
end OAI.NumberTheory.Langlands.LatticeModifications.Compression

