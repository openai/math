/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ink.Potential

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
set_option synthInstance.maxSize 4096


namespace Ink

/-- Sampling with residue weights. -/
structure Meter (G : Scale) where
  K : HFinset hPrimes
  [light : G.Light K]
  w : HPrime → G.R
  legal : Legal w
  nn (p) : 0 ≤ w p
  pos : 0 < Scale.sumOn K w

attribute [instance] Meter.light

namespace Meter

open Filter

variable {G : Scale} (M : Meter G)
  {f g : HPrime → G.R}

def mean (f : HPrime → G.R) :=
  Scale.sumOn M.K (fun p => M.w p * f p) / Scale.sumOn M.K M.w

private lemma any : ∃ p, p ∈ M.K := by
  by_contra! no
  have lw : Legal M.w := M.legal
  have le : Scale.sumOn M.K M.w ≤ 0 := by
    focus_sum +ae
    intro p hp
    exact (no p hp).elim
  exact M.pos.not_ge le

lemma mean_const (c : G.R) : M.mean (fun _ => c) = c := by
  have lw : Legal M.w := M.legal
  unfold mean
  rw [div_eq_iff M.pos.ne']
  focus_sum
  intro; ring

lemma mean_add (lf : Legal f) (lg : Legal g) :
    M.mean (fun p => f p + g p) = M.mean f + M.mean g := by
  have lw : Legal M.w := M.legal
  unfold mean
  rw [←add_div]
  congr 1
  focus_sum; intro; ring


lemma witness (lf : Legal f) (lg : Legal g) :
    ∃ p ∈ M.K, M.mean f - M.mean g ≤ f p - g p := by
  classical
  obtain ⟨j,hj⟩ := M.any
  have : Nonempty (ISub (HFinset.pred M.K)) := ⟨isub j (HFinset.mem_pred.mpr hj)⟩
  have := Scale.Small.testable G (ISub (HFinset.pred M.K))
  obtain ⟨k,m⟩ := Legal.exists_max (f := fun p : ISub (HFinset.pred M.K) => f (ival p) - g (ival p)) (by legal)
  refine ⟨ival k,HFinset.mem_pred.mp (ival_mem k),?_⟩
  unfold mean
  rw [←sub_div, div_le_iff₀ M.pos]
  have lw : Legal M.w := M.legal
  focus_sum +ae
  intro p hp
  have n := m (isub p (HFinset.mem_pred.mpr hp))
  rw [ival_isub] at n
  cash only [n,M.nn p]

lemma mean_mono (lf : Legal f) (lg : Legal g) {c : G.R}
    (h : ∀ p ∈ M.K, f p ≤ₐ[2] g p + c) :
    M.mean f ≤ₐ[2] M.mean g + c := by
  obtain ⟨p,hp,i⟩ := M.witness lf lg
  trop only [i,h p hp]

structure Loss (f : HPrime → G.R) : Prop where
  legal : Legal f
  nn : ∀ p ∈ M.K, 0 ≤ₐ[2] f p
  upper : M.mean f ≤ₐ[2] 0

lemma zero : M.Loss (fun _ => 0) :=
  ⟨by legal, fun _ _ => .refl _, by rw [mean_const]; trop⟩


lemma upper (lf : Legal f)
    (h : ∀ e : G.R, 0 < e → 1 ≼ e → e ≼ 1 →
      ∃ g, Legal g ∧ M.mean g ≤ₐ[2] 0 ∧ ∀ p ∈ M.K, f p ≤ₐ[2] g p + e) :
    M.mean f ≤ₐ[2] 0 := by
  by_contra k
  obtain ⟨g,lg,l,u⟩ := h (min 1 (M.mean f / 2)) (by trop) (by trop) (by trop)
  trop only [k,l,M.mean_mono lf lg u]

/-- "Typically": in K when some one loss is negligible.
This avoids having to form any external measurability predicates beyond
legality. -/
def typical : Filter HPrime where
  sets := {s | ∃ f, M.Loss f ∧ (∀ p ∈ M.K, f p ≺ 1 → p ∈ s)}
  univ_sets := ⟨_,M.zero,by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨f,l,h⟩ k
    exact ⟨f,l, fun p hp n => k (h p hp n)⟩
  inter_sets := by
    rintro _ _ ⟨f,i,h⟩ ⟨g,j,k⟩
    have lf : Legal f := i.legal
    have lg : Legal g := j.legal
    refine ⟨fun p => f p + g p,
      ⟨by legal, fun p hp => by trop only [i.nn p hp, j.nn p hp], ?_⟩,?_⟩
    · rw [M.mean_add lf lg]; trop only [i.upper,j.upper]
    · intro p hp n
      have a := i.nn p hp
      have b := j.nn p hp
      exact ⟨h p hp (by trop), k p hp (by trop)⟩


lemma support : ∀ᶠ p in M.typical, p ∈ M.K :=
  ⟨_,M.zero,fun _ hp _ => hp⟩

instance : M.typical.NeBot := by
  rw [← frequently_true_iff_neBot]
  rintro ⟨f,l,h⟩
  obtain ⟨p,hp,i⟩ := M.witness M.zero.legal l.legal
  rw [mean_const] at i
  exact h p hp (by trop only [i,l.nn p hp,l.upper]) trivial

lemma Loss.thin {M : Meter G} (l : M.Loss f) : ∀ᶠ p in M.typical, f p ≺ 1 :=
  ⟨_,l,fun _ _ n => n⟩
