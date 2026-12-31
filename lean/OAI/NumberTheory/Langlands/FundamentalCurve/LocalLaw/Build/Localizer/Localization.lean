module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.PL.Pl
public import Mathlib.Algebra.Order.Pi
import Mathlib.Tactic.Linarith

/-!
# Localization in a price interval
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Filter Topology Set
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  {m : Mean X} {p : X → ℝ} {a b : ℝ}

/-- A defect which is subadditive on disjoint sums of nonnegative
piecewise linear functions, and can't increase fast in the L¹ norm. -/
structure Localizer (m : Mean X) (p : X → ℝ) (D : (X → ℝ) → ℝ) : Prop where
  sub {f g} : PL p f → PL p g → 0 ≤ f → 0 ≤ g → (∀ x, f x = 0 ∨ g x = 0) →
    D (f + g) ≤ D f + D g
  lip : ∃ K : ℝ, 0 ≤ K ∧ ∀ {f g}, PL p f → PL p g → 0 ≤ f → f ≤ g →
    D g ≤ D f + K * m.expect (g - f)

namespace Localizer

variable {D : (X → ℝ) → ℝ}

private theorem split (H : Localizer m p D) (cp : Continuous p)
    {t s : ℝ} (h : t < s) {g} (hg : PL p g) (hg0 : 0 ≤ g)
    (left : ∀ f, PL p f → 0 ≤ f → (∀ x, 0 < f x → p x ≤ s) → D f ≤ 0)
    (right : ∀ f, PL p f → 0 ≤ f → f ≤ g → (∀ x, 0 < f x → t < p x) → D f ≤ 0) :
    D g ≤ 0 := by
  obtain ⟨M,hM⟩ := (isCompact_range (hg.continuous cp)).bddAbove
  set c := max M 0
  have c0 : 0 ≤ c := le_max_right ..
  have bound (x) : g x ≤ c := (hM (mem_range_self x)).trans (le_max_left ..)
  let r (u : ℝ) := fun x => min (g x) (max (u*(p x - t)-c) 0)

  have pr u : PL p (r u) :=
    hg.inf (((((PL.price (p := p)).sub (.const t)).smul u).sub (.const c)).sup .zero)
  have r0 u : 0 ≤ r u := fun x => le_min (hg0 x) (le_max_right ..)
  have rg u : r u ≤ g := fun _ => min_le_left ..

  obtain ⟨K,hK,k⟩ := H.lip
  let S := (fun u => K*m.expect (r u)) '' Ici (c/(s-t))
  have hb : BddAbove S := by
    refine ⟨K*m.expect g, ?_⟩
    rintro _ ⟨u,-,rfl⟩
    exact mul_le_mul_of_nonneg_left (m.mono ((pr u).continuous cp)
      (hg.continuous cp) (rg u)) hK
  suffices sSup S ≤ sSup S - D g by linarith
  apply csSup_le (nonempty_Ici.image _)
  rintro _ ⟨u,hu,rfl⟩
  have u0 : 0 ≤ u := le_trans (div_nonneg c0 (sub_nonneg.mpr h.le)) hu
  have b : c ≤ u * (s-t) := (div_le_iff₀ (sub_pos.mpr h)).mp hu

  let l := g - r (2*u)
  have pl := hg.sub (pr (2*u))
  have l0 := sub_nonneg.mpr (rg (2*u))
  have lg : l ≤ g := sub_le_self _ (r0 _)
  have low x (k : c ≤ u*(p x-t)) : l x = 0 := by
    apply sub_eq_zero.mpr
    exact (min_eq_left ((bound x).trans (le_max_of_le_left (by linarith only [k])))).symm
  have high x (hx : 0 < r u x) : c < u*(p x-t) :=
    sub_pos.mp ((lt_max_iff.mp (lt_min_iff.mp hx).2).resolve_right (lt_irrefl _))

  have disj x : l x = 0 ∨ r u x = 0 :=
    or_iff_not_imp_right.mpr fun hx => low x (high x (lt_of_le_of_ne (r0 u x) (Ne.symm hx))).le
  have d : D (l + r u) ≤ 0 := by
    refine (H.sub pl (pr u) l0 (r0 u) disj).trans (add_nonpos (left _ pl l0 ?_)
      (right _ (pr u) (r0 u) (rg u) ?_))
    · intro x hx; by_contra! k
      exact hx.ne' (low x (b.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right k.le _) u0)))
    · intro x hx
      exact sub_pos.mp (pos_of_mul_pos_right (c0.trans_lt (high x hx)) u0)
  have dg : D g ≤ K * m.expect (g - (l + r u)) := by
    refine (k (pl.add (pr u)) hg (add_nonneg l0 (r0 _)) ?_).trans (add_le_of_nonpos_left d)
    intro x
    change l x + r u x ≤ _
    rcases disj x with h|h
    · rw [h,zero_add]
      exact rg u x
    · rw [h,add_zero]
      exact lg x
  rw [sub_add_eq_sub_sub, show g - l = _ from sub_sub_cancel g _,
    show m.expect (_ - _) = _ from m.expect_sub _ _] at dg
  have e : K*m.expect (r (2*u)) ≤ sSup S :=
    le_csSup hb ⟨2*u, (mem_Ici.mp hu).trans (by linarith only [u0]), rfl⟩
  exact le_sub_comm.mpr (dg.trans (by rw [mul_sub]; exact sub_le_sub_right e _))


theorem global (H : Localizer m p D) (cp : Continuous p)
    (hab : ∀ x, p x ∈ Icc a b)
    (loc : ∀ y ∈ Icc a b, ∃ δ : ℝ, 0 < δ ∧ ∀ g, PL p g → 0 ≤ g →
      (∀ x, 0 < g x → |p x - y| < δ) → D g ≤ 0) :
    ∀ g, PL p g → 0 ≤ g → D g ≤ 0 := by
  by_contra! bad
  obtain ⟨g,pg,g0,dg⟩ := bad
  let S := {s | ∀ f, PL p f → 0 ≤ f → (∀ x, 0 < f x → p x ≤ s) → D f ≤ 0}
  have upper (s) (hs : s ∈ S) : s ≤ b := by
    by_contra! h
    exact dg.not_ge (hs g pg g0 fun x _ => (hab x).2.trans h.le)
  have hb : BddAbove S := ⟨b,fun _ => upper _⟩
  have ha : a ∈ S := by
    obtain ⟨x⟩ := m.nonempty
    obtain ⟨δ,d,h⟩ := loc a ⟨le_rfl,(hab x).1.trans (hab x).2⟩
    exact fun f pf f0 k => h f pf f0 fun x hx => by
      simpa [le_antisymm (k x hx) (hab x).1]
  have ne := nonempty_of_mem ha
  obtain ⟨δ,d,h⟩ := loc (sSup S) ⟨le_csSup hb ha,csSup_le ne upper⟩
  obtain ⟨s,hs,big⟩ := exists_lt_of_lt_csSup ne (sub_lt_self _ d)

  suffices sSup S + δ/2 ∈ S from
    (lt_add_of_pos_right _ (half_pos d)).not_ge (le_csSup hb this)
  intro f pf f0 k
  apply H.split cp big pf f0 hs
  intro r pr r0 rf right
  apply h _ pr r0
  intro x hx
  apply abs_lt.mpr
  constructor <;>
    linarith only [d,k x (hx.trans_le (rf x)),right x hx]

/-- Error toll, dominating a uniformly small coefficient and
a uniformly small truncated error. -/
def toll (ε t : ℝ) := ε*t + min t ε

omit [CompactSpace X] in
private theorem adjust (H : Localizer m p D) (cp : Continuous p)
    (q : ℝ → ℝ) (cq : Continuous q) (mq : Monotone q) (z : q 0 = 0) :
    Localizer m p (fun g => D g - m.expect (fun x => q (g x))) where
  sub {f g} pf pg f0 g0 d := by
    have e := m.congr (f := fun x => q ((f+g) x)) (g := fun x => q (f x) + q (g x)) fun x => by
      rcases d x with h|h <;> simp [h,z]
    rw [e,Mean.expect_add]
    linarith only [H.sub pf pg f0 g0 d]
  lip := by
    obtain ⟨K,k,h⟩ := H.lip
    refine ⟨K,k,?_⟩
    intro f g pf pg f0 fg
    have e : m.expect (fun x => q (f x)) ≤ m.expect (fun x => q (g x)) :=
      m.mono (cq.comp (pf.continuous cp)) (cq.comp (pg.continuous cp)) fun x => mq (fg x)
    linarith only [h pf pg f0 fg, e]


theorem toll_continuous (ε : ℝ) : Continuous (toll ε) :=
  (continuous_const.mul continuous_id).add (continuous_id.min continuous_const)

/-- Local smallness in each price band implies a global bound. -/
theorem vanishes (H : Localizer m p D) (cp : Continuous p)
    (hab : ∀ x, p x ∈ Icc a b)
    (loc : ∀ ε : ℝ, 0 < ε → ∀ y ∈ Icc a b, ∃ δ : ℝ, 0 < δ ∧ ∀ g,
      PL p g → 0 ≤ g → (∀ x, 0 < g x → |p x - y| < δ) →
      D g ≤ m.expect (fun x => toll ε (g x))) :
    ∀ g, PL p g → 0 ≤ g → D g ≤ 0 := by
  intro g pg g0
  have bound (ε) (he : 0 < ε) : D g ≤ ε*(m.expect g + 1) := by
    have h := H.adjust cp (toll ε) (toll_continuous ε)
      (fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left h he.le) (min_le_min h le_rfl))
      (by simp [toll, he.le])
    have c := pg.continuous cp
    calc
      _ ≤ m.expect (fun x => toll ε (g x)) := sub_nonpos.mp (h.global cp hab
        (fun y hy => (loc ε he y hy).imp fun _ ⟨k,t⟩ =>
          ⟨k,fun _ p z h => sub_nonpos.mpr (t _ p z h)⟩) g pg g0)

      _ ≤ m.expect (fun x => ε*g x+ε) :=
        m.mono ((toll_continuous ε).comp c)
          ((c.const_mul ε).add continuous_const) fun _ =>
            add_le_add le_rfl (min_le_right ..)
      _ = _ := by rw [Mean.expect_add,Mean.expect_const,Mean.expect_const_mul,mul_add,mul_one]
  have h : 0 < m.expect g + 1 := add_pos_of_nonneg_of_pos
    (m.nonneg (pg.continuous cp) g0) zero_lt_one
  by_contra! d
  have u := bound _ (div_pos (half_pos d) h)
  rw [div_mul_cancel₀ _ h.ne'] at u
  exact (half_lt_self d).not_ge u

end Localizer
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
