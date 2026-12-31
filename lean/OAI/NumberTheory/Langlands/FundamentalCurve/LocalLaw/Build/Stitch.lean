module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Curve.AdaptMeans
import Mathlib.Tactic.Linarith

/-!
# Adaptive stitching

A local functional, convex and bounded in nonnegative prices.
If its values at constant prices are given by call integrals
of a continuous family of laws, then at an adapted price
they are still the corresponding integrals.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Filter Topology Set
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  {m : Mean X} {p : X → ℝ} {a b : ℝ}

structure Shape (p f : X → ℝ) : Prop where
  pl : PL p f
  sign : 0 ≤ f

/-- The sewing functional. -/
structure Stitch (m : Mean X) (p : X → ℝ)
    (L : (X → ℝ) → (X → ℝ) → ℝ) : Prop where
  bound {u g} : Shape p u → Shape p g → L u g ≤ m.expect g
  lip {u f g} : Shape p u → Shape p f → Shape p g → f ≤ g →
    L u g - L u f ∈ Icc 0 (m.expect (g - f))
  mid {u v w g} : Shape p u → Shape p v → Shape p w → Shape p g →
    (∀ x, v x = (1-1/2)*u x + 1/2*w x) →
    L v g ≤ (1-1/2)*L u g + 1/2*L w g
  same {u v g} : Shape p u → Shape p v → Shape p g → u ≤ v →
    (∀ x, 0 < g x → u x = v x) → L u g = L v g
  add {u f g} : Shape p u → Shape p f → Shape p g →
    (∀ x, f x = 0 ∨ g x = 0) → L u (f + g) = L u f + L u g


omit [TopologicalSpace X] [CompactSpace X] in
lemma Shape.const {c : ℝ} (h : 0 ≤ c) : Shape p (fun _ => c) := ⟨.const _,fun _ => h⟩

namespace Stitch

variable {L : (X → ℝ) → (X → ℝ) → ℝ} {u v f g : X → ℝ}
variable (H : Stitch m p L)

include H

omit [CompactSpace X] in
theorem anti (hu : Shape p u) (hv : Shape p v) (hg : Shape p g) (h : u ≤ v) :
    L v g ≤ L u g := by
  let S := {t | ∃ w, Shape p w ∧ u ≤ w ∧ t = L w g}
  have hb : BddAbove S := by
    refine ⟨m.expect g,?_⟩
    rintro _ ⟨w,hw,-,rfl⟩
    exact H.bound hw hg
  have hv : L v g ∈ S := ⟨v,hv,h,rfl⟩
  apply (le_csSup hb hv).trans
  suffices sSup S ≤ (1-1/2)*L u g + 1/2*sSup S by linarith
  apply csSup_le (nonempty_of_mem hv)
  rintro _ ⟨w,hw,k,rfl⟩
  have hz : Shape p (w + (w-u)) := ⟨hw.pl.add (hw.pl.sub hu.pl),
    add_nonneg hw.sign (sub_nonneg.mpr k)⟩
  refine (H.mid hu hw hz hg (fun x => by simp only [Pi.add_apply,Pi.sub_apply]; ring)).trans ?_
  have z := le_csSup hb ⟨_,hz,k.trans (le_add_of_nonneg_right (sub_nonneg.mpr k)),rfl⟩
  linarith only [z]


omit [CompactSpace X] in
theorem compare (hu : Shape p u) (hv : Shape p v) (hg : Shape p g)
    (h : ∀ x, 0 < g x → u x ≤ v x) : L v g ≤ L u g := by
  have k : Shape p (u ⊔ v) := ⟨hu.pl.sup hv.pl, hu.sign.trans le_sup_left⟩
  rw [H.same hv k hg le_sup_right (fun x hx => (sup_eq_right.mpr (h x hx)).symm)]
  exact H.anti hu k hg le_sup_left

omit H [CompactSpace X] in
private def cost (m : Mean X) (F g : X → ℝ) := m.expect (fun x => max (g x - F x) 0)

omit H [CompactSpace X] in
private theorem increment {F : X → ℝ} (c : Continuous F)
    (cf : Continuous f) (cg : Continuous g) (h : f ≤ g) :
    cost m F g - cost m F f ∈ Icc 0 (m.expect (g - f)) := by
  have ck := ((cg.sub c).max (continuous_const (y := 0))).sub
    ((cf.sub c).max (continuous_const (y := 0)))
  unfold cost
  rw [← Mean.expect_sub]
  constructor
  · exact m.nonneg ck fun x => sub_nonneg.mpr (max_le_max
      (sub_le_sub_right (h x) _) le_rfl)
  refine m.mono ck (cg.sub cf) ?_
  intro x
  rw [sub_le_iff_le_add,add_max,add_zero]
  exact max_le_max (by rw [Pi.sub_apply]; linarith) (sub_nonneg.mpr (h x))


omit [CompactSpace X] in
private theorem localizer (cp : Continuous p) {F : X → ℝ} (c : Continuous F)
    (F0 : 0 ≤ F) (p0 : Shape p p) :
    Localizer m p (fun g => |L p g - cost m F g|) where
  sub {f g} pf pg f0 g0 h := by
    have e : cost m F (f+g) = cost m F f + cost m F g := by
      unfold cost
      rw [←Mean.expect_add]
      refine m.congr ?_
      intro x
      have z : max (-F x) 0 = 0 := max_eq_right (neg_nonpos.mpr (F0 x))
      rcases h x with t|t <;> simp [t,z]
    rw [e,H.add p0 ⟨pf,f0⟩ ⟨pg,g0⟩ h,add_sub_add_comm]
    exact abs_add_le ..
  lip := by
    refine ⟨1,zero_le_one,?_⟩
    intro f g pf pg f0 h
    obtain ⟨i,j⟩ := H.lip p0 ⟨pf,f0⟩ ⟨pg,f0.trans h⟩ h
    obtain ⟨s,t⟩ := increment (m := m) c (pf.continuous cp) (pg.continuous cp) h
    apply abs_le.mpr
    constructor
    · linarith only [i,t,neg_abs_le (L p f - cost m F f)]
    · linarith only [j,s,le_abs_self (L p f - cost m F f)]

omit H [CompactSpace X] in
private theorem pert {F G : X → ℝ} (c : Continuous F) (d : Continuous G)
    (e : Continuous g) (g0 : 0 ≤ g) (F0 : 0 ≤ F)

    {ε : ℝ} (he : 0 ≤ ε) (h : ∀ x, 0 < g x → G x - F x ≤ ε) :
    cost m F g - cost m G g ≤ m.expect (fun x => Localizer.toll ε (g x)) := by
  rw [cost,cost,← Mean.expect_sub]
  refine m.mono (((e.sub c).max continuous_const).sub ((e.sub d).max continuous_const))
    ((Localizer.toll_continuous _).comp e) ?_
  intro x
  have k : max (g x - F x) 0 - max (g x - G x) 0 ≤ g x :=
    (sub_le_self _ (le_max_right ..)).trans (max_le (sub_le_self _ (F0 x)) (g0 x))
  refine le_add_of_nonneg_of_le (mul_nonneg he (g0 x)) (le_min k ?_)
  by_cases u : 0 < g x
  · rw [sub_le_iff_le_add,add_max,add_zero]
    exact max_le_max (by linarith only [h x u]) he
  · exact k.trans ((not_lt.mp u).trans he)


/-- Adaptive stitching. -/
theorem value (a0 : 0 ≤ a) {F : ℝ → X → ℝ} (c : Curve p a b F)
    (pos : ∀ t ∈ Icc a b, 0 ≤ F t)
    (atConst : ∀ t ∈ Icc a b, ∀ f, Shape p f →
      L (fun _ => t) f = m.expect (fun x => max (f x - F t x) 0))
    (pg : Shape p g) :
    L p g = m.expect (fun x => max (g x - F (p x) x) 0) := by
  have ok : Shape p p := ⟨.price,fun x => a0.trans (c.range x).1⟩
  have nn : 0 ≤ fun x => F (p x) x := fun x => pos _ (c.range x) x
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm
    ((H.localizer c.cp c.diag nn ok).vanishes c.cp c.range ?_ g pg.pl pg.sign)
    (abs_nonneg _)
  intro ε he y hy
  obtain ⟨δ,d,close⟩ := c.tube (half_pos he) hy
  refine ⟨_,half_pos d,?_⟩
  intro f pf f0 cut
  have shape : Shape p f := ⟨pf,f0⟩
  have cf := pf.continuous c.cp
  have near {t} (ht : t ∈ Icc a b) (h : |t-y| < δ) x (hx : 0 < f x) :
      |F t x - F (p x) x| ≤ ε := by
    obtain ⟨i,j⟩ := abs_lt.mp (close t ht h x)
    obtain ⟨k,l⟩ := abs_lt.mp (close _ (c.range x) ((cut x hx).trans (half_lt_self d)) x)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨l,r⟩ := hy
  apply abs_le.mpr
  constructor
  · let t := min b (y+δ/2)
    have yt : y ≤ t := le_min r (by linarith)
    have ht : t ∈ Icc a b := ⟨l.trans yt, min_le_left ..⟩
    have s : |t-y| < δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr yt), sub_lt_iff_lt_add]
      exact (min_le_right ..).trans_lt (by linarith)
    rw [neg_le, neg_sub]
    have k := H.compare ok (.const (a0.trans ht.1)) shape
      (fun x hx => le_min (c.range x).2 (by linarith only [(abs_lt.mp (cut x hx)).2]))
    rw [atConst t ht _ shape] at k
    exact (sub_le_sub_left k _).trans
      (pert c.diag (c.fix ht) cf f0 nn he.le fun x hx => (abs_le.mp (near ht s x hx)).2)
  · let t := max a (y-δ/2)
    have ty : t ≤ y := max_le l (by linarith)
    have ht : t ∈ Icc a b := ⟨le_max_left .., ty.trans r⟩
    have s : |t-y| < δ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ty), sub_lt_comm]
      exact lt_of_lt_of_le (by linarith) (le_max_right ..)
    have k := H.compare (.const (a0.trans ht.1)) ok shape
      (fun x hx => max_le (c.range x).1 (by linarith only [(abs_lt.mp (cut x hx)).1]))
    rw [atConst t ht _ shape] at k
    exact (sub_le_sub_right k _).trans
      (pert (c.fix ht) c.diag cf f0 (pos t ht) he.le fun x hx => by
        linarith only [(abs_le.mp (near ht s x hx)).1])

end Stitch
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
