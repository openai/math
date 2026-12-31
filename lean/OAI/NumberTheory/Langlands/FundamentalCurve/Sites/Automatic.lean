module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Functions
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.FracDense
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Invertible
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

/-!
# Automatic generation for invertible fractions

Here generation is automatic *at each test* with a schematically dense
principal open inside the patch. In particular at such a test an inverse
identity factors pointwise, not just locally. We do not assume the patch
variant is quasi-compact.
-/

noncomputable section
open PrimeSpectrum Filter

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}

namespace Display.Patch
variable (U : D.Patch) {d : X.base.unop}

/-- The scalar ideal cut out by intersection with dM. -/
def numerator (M : U.At X) (d : X.base.unop) : Ideal X.base.unop :=
  (M.map (d • LinearMap.id)).comap (Algebra.linearMap _ _)

theorem mem_numerator {M : U.At X} {a} :
    a ∈ U.numerator M d ↔ ∃ x ∈ M, d • x = algebraMap _ _ a :=
  Submodule.mem_map

theorem map_numerator_le (M : U.At X) (d : X.base.unop) (f : Y ⟶ X) :
    (U.numerator M d).map (coeff (baseMap f)) ≤
      U.numerator (U.extend f M) (coeff (baseMap f) d) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  obtain ⟨x, hx, e⟩ := (U.mem_numerator).mp ha
  exact (U.mem_numerator).mpr ⟨_, U.mem_extend f hx, by
    rw [← U.pull_smul, e, U.pull_algebraMap]⟩

theorem clears (hd : IsRegular d) (h : basicOpen d ≤ U.on X)
    (x : U.sections X) :
    ∀ᶠ n : ℕ in atTop, ∃ a : X.base.unop, d ^ n • x = algebraMap _ _ a := by
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj d (Reg.res h x)
  refine eventually_atTop.mpr ⟨n, fun m hm => ?_⟩
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨a * d ^ l, Reg.res_injective_basic hd h ?_⟩
  rw [Algebra.smul_def, mul_comm _ x, map_mul, AlgHom.commutes, AlgHom.commutes,
    map_mul, map_pow, map_pow, pow_add, ← mul_assoc, e]

theorem clears_extend (hd : IsRegular d) (h : basicOpen d ≤ U.on X)
    {M : U.At X} {f : Y ⟶ X} {y} (hy : y ∈ U.extend f M) :
    ∀ᶠ n : ℕ in atTop, ∃ a ∈ (U.numerator M (d ^ n)).map (coeff (baseMap f)),
      coeff (baseMap f) (d ^ n) • y = algebraMap _ _ a := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x,hx,rfl⟩ := hy
    refine (U.clears hd h x).mono ?_
    rintro n ⟨a,e⟩
    exact ⟨_, Ideal.mem_map_of_mem _ (U.mem_numerator.mpr ⟨x,hx,e⟩), by
      rw [← U.pull_smul, e, U.pull_algebraMap]⟩
  | zero => exact Eventually.of_forall (fun n => ⟨0, by simp⟩)
  | add _ _ _ _ h₁ h₂ =>
    refine (h₁.and h₂).mono ?_
    rintro n ⟨⟨a,ha,ea⟩, b,hb,eb⟩
    exact ⟨_, add_mem ha hb, by rw [smul_add, ea, eb, map_add]⟩

  | smul r _ _ ih =>
    refine ih.mono ?_
    rintro n ⟨a,ha,ea⟩
    exact ⟨_, Ideal.mul_mem_left _ r ha, by
      rw [smul_comm _ r, ea, Algebra.smul_def, map_mul]⟩

theorem smul_injective (hd : IsRegular d) :
    Function.Injective (fun x : U.sections X => d • x) := by
  simp only [Algebra.smul_def]
  exact (Reg.regular_algebraMap hd).left

end Display.Patch

namespace Frac
variable [IsSite D] {U : D.Patch} (I : Frac U)

/-- The numerator ideal is given by pulling back from any vertical cover
(not asserting that it already commutes with extension). -/
theorem numerator_descent (c : VCover X) {d : X.base.unop} (hd : IsRegular d) :
    U.numerator (I.on X) d =
      ⨅ i, Ideal.comap (coeff (baseMap (c.f i)))
        (U.numerator (I.on (c.Y i)) (coeff (baseMap (c.f i)) d)) := by
  refine le_antisymm (le_iInf (fun i a ha => ?_)) ?_
  · obtain ⟨x,hx,e⟩ := U.mem_numerator.mp ha
    exact U.mem_numerator.mpr ⟨_, I.pull_mem (c.f i) hx, by
      rw [← U.pull_smul, e, U.pull_algebraMap]⟩
  intro a ha
  choose x hx ex using (fun i => U.mem_numerator.mp
    ((Ideal.mem_comap).mp (Ideal.mem_iInf.mp ha i)))

  have ep (i : c.ι) {P} (p : P ⟶ c.Y i) :
      coeff (baseMap (p ≫ c.f i)) d • U.pull p (x i) =
        algebraMap _ _ (coeff (baseMap (p ≫ c.f i)) a) := by
    rw [baseMap_comp]
    change coeff _ (coeff _ d) • _ = _
    rw [← U.pull_smul, ex, U.pull_algebraMap]
    rfl
  have hm : Matching U.reg c.f x := by
    apply Matching.of_squares
    intro i j
    obtain ⟨P,p,q,_,sq,b⟩ := (c.vflat j).exists_square (c.f i)
    have hf : IsFlatMap (baseMap (p ≫ c.f i)) := by
      rw [baseMap_comp]
      exact ((c.vflat j).flat.baseChange b).comp (c.vflat i).flat
    refine ⟨P,p,q,sq, U.smul_injective (hf.regular hd) ?_⟩
    change _ • U.pull p (x i) = _ • U.pull q (x j)
    rw [ep, sq.w, ep]
  obtain ⟨z,hz,_⟩ := c.covering.glues U.isSheaf_reg x hm
  change U.sections X at z
  change ∀ i, U.pull (c.f i) z = x i at hz
  refine U.mem_numerator.mpr ⟨z, I.of_locally (c.covering.locally ?_), ?_⟩
  · intro i P p
    rw [← U.pull_pull, hz]
    exact I.pull_mem p (hx i)
  · refine c.covering.ext U.isSheaf_reg ?_
    intro i
    change U.pull (c.f i) _ = U.pull (c.f i) _
    rw [U.pull_smul, U.pull_algebraMap, hz, ex]

/-- Flat extension descends: membership in the extension of `I(X)` suffices
to test on extensions of `I` on a vertical cover of `X`. -/
theorem extend_descent (hd : U.HasDense X) {f : Y ⟶ X} (hf : IsFlatMap (baseMap f))
    {y : U.sections Y} (c : VCover X)
    (hy : ∀ i, ∃ (P : D.Test) (p : P ⟶ Y) (q : P ⟶ c.Y i),
      IsPullback p q f (c.f i) ∧ U.pull p y ∈ U.extend q (I.on (c.Y i))) :
    y ∈ U.extend f (I.on X) := by
  obtain ⟨d,hr,h⟩ := hd
  let fy (a : X.base.unop) := coeff (baseMap f) a
  have ev : ∀ᶠ n : ℕ in atTop, ∀ i, ∀ a,
      fy (d ^ n) • y = algebraMap Y.base.unop _ a →
      a ∈ (Ideal.comap (coeff (baseMap (c.f i))) (U.numerator (I.on (c.Y i))
        (coeff (baseMap (c.f i)) (d ^ n)))).map (coeff (baseMap f)) := by
    refine eventually_all.mpr (fun i => ?_)
    obtain ⟨P,p,q,sq,hp⟩ := hy i
    have b := (c.vflat i).base_square sq
    have dY : U.HasDense Y := ⟨_, hf.regular hr, U.pull_basic h f⟩
    have dP := dY.pull p ((c.vflat i).flat.baseChange b)
    refine (U.clears_extend ((c.vflat i).flat.regular hr)
      (U.pull_basic h (c.f i)) hp).mono ?_
    rintro n ⟨a',ha',e'⟩ a e
    rw [← map_pow] at ha' e'
    have eq : coeff (baseMap p) a = a' := by
      apply dP.injective
      unfold fy at e
      rw [← U.pull_algebraMap, ← e, U.pull_smul, coeff_square b, e']
    rwa [hf.map_comap b, Ideal.mem_comap, eq]
  obtain ⟨n, hn, a, ha⟩ := (ev.and
    (U.clears (hf.regular hr) (U.pull_basic h f) y)).exists
  rw [← map_pow] at ha
  have hm : a ∈ (U.numerator (I.on X) (d ^ n)).map (coeff (baseMap f)) := by
    rw [I.numerator_descent c (hr.pow n), hf.map_iInf]
    exact Ideal.mem_iInf.mpr (fun i => hn i a ha)
  obtain ⟨z,hz,ez⟩ := U.mem_numerator.mp (U.map_numerator_le _ _ f hm)
  have eq : z = y := U.smul_injective (hf.regular (hr.pow n)) (ez.trans ha.symm)
  rwa [eq] at hz

end Frac

variable {U : D.Patch} {m I J : Frac U}

namespace Display.Patch

theorem loc_one (f : Y ⟶ X) :
    U.loc f 1 = (1 : Frac U).on Y := by
  ext y : 1
  rw [mem_loc, Frac.mem_one]
  simp only [extend_one]
  rfl

theorem loc_absorb (hp : InversePair m I J) (hs : m ≤ 1) (f : Y ⟶ X) :
    U.extend f (I.on X * J.on X) * I.on Y ≤ U.loc f (I.on X) := by
  rw [extend_mul, mul_assoc]
  have h : U.extend f (J.on X) * I.on Y ≤ U.loc f 1 := by
    rw [loc_one]
    calc
      _ ≤ J.on Y * I.on Y := mul_le_mul' (Frac.extend_le _ le_rfl) le_rfl
      _ ≤ (J * I).on Y := Frac.mul_le_on_mul ..
      _ ≤ _ := hp.symm.mul_eq.symm ▸ hs Y
  refine (mul_le_mul' (U.extend_le_loc f _) h).trans ?_
  simpa only [mul_one] using U.loc_mul_le f (I.on X) 1

theorem loc_of_cover {f : Y ⟶ X} {M : U.At X} {y} (c : VCover Y)
    (h : ∀ i, U.pull (c.f i) y ∈ U.loc (c.f i ≫ f) M) :
    y ∈ U.loc f M := by
  refine U.loc_of_locally (c.covering.locally (fun i _ p => ?_))
  rw [← U.pull_pull, Category.assoc]
  exact U.pull_mem_loc _ (h i)

end Display.Patch

namespace InversePair
variable [IsSite D]

private theorem via_absorb (hp : InversePair m I J) (hm : m.GeneratedAt X)
    (f : Y ⟶ X)
    (ha : ∀ {Z} (p : Z ⟶ Y), IsFlatMap (baseMap p) →
      U.extend (p ≫ f) (m.on X) * I.on Z ≤ U.loc (p ≫ f) (I.on X)) :
    I.on Y ≤ U.loc f (I.on X) := by
  intro y hy
  rw [← hp.fst] at hy
  obtain ⟨c,hc⟩ := (Frac.mem_mul.mp hy).vcover
  refine Display.Patch.loc_of_cover c (fun i => ?_)
  suffices m.on (c.Y i) * I.on (c.Y i) ≤ _ from this (hc i)
  refine Submodule.mul_le.mpr fun a ha' b hb => ?_
  obtain ⟨v,hv⟩ := (U.mem_loc.mp (hm.generated.gen (c.f i ≫ f) ha')).vcover
  refine Display.Patch.loc_of_cover v (fun j => ?_)
  have hh := ha (v.f j ≫ c.f i) (by
    rw [baseMap_comp]; exact (v.vflat j).flat.comp (c.vflat i).flat)
  rw [Category.assoc] at hh
  rw [map_mul]
  exact hh (Submodule.mul_mem_mul (hv j) (I.pull_mem _ hb))

private theorem flat_absorb (hp : InversePair m I J) (hs : m ≤ 1)
    (hd : U.HasDense X) {f : Y ⟶ X} (hf : IsFlatMap (baseMap f)) :
    U.extend f (m.on X) * I.on Y ≤ U.loc f (I.on X) := by
  refine le_trans ?_ (U.extend_le_loc _ _)
  refine Submodule.mul_le.mpr fun a ha b hb => ?_
  suffices U.extend f (m.on X) ≤
      (U.extend f (I.on X)).comap (LinearMap.mulRight _ b) from this ha
  refine U.extend_le.mpr fun x hx => ?_
  rw [← hp.mul_eq] at hx
  obtain ⟨c,hc⟩ := (Frac.mem_mul.mp hx).vcover
  change U.pull f x * b ∈ U.extend f (I.on X)
  refine I.extend_descent hd hf c fun i => ?_
  obtain ⟨P,p,q,_,sq,e⟩ := (c.vflat i).exists_square f
  have dP := (hd.pull f hf).pull p ((c.vflat i).flat.baseChange e)
  refine ⟨P,p,q,sq,?_⟩
  rw [← dP.loc_eq, map_mul, U.pull_pull, sq.w, ← U.pull_pull]
  exact Display.Patch.loc_absorb hp hs q
    (Submodule.mul_mem_mul (U.mem_extend q (hc i)) (I.pull_mem _ hb))

theorem flat_extend (hp : InversePair m I J) (hs : m ≤ 1)
    (hd : U.HasDense X) (hm : m.GeneratedAt X)
    {f : Y ⟶ X} (hf : IsFlatMap (baseMap f)) :
    I.on Y = U.extend f (I.on X) := by
  rw [← (hd.pull f hf).loc_eq]
  refine le_antisymm (via_absorb hp hm f ?_) (Frac.loc_le _ le_rfl)
  exact fun _ h => flat_absorb hp hs hd (by rw [baseMap_comp]; exact h.comp hf)

private theorem mul_dense (hp : InversePair m I J) (hs : m ≤ 1)
    (hd : U.HasDense X) (hm : m.GeneratedAt X) :
    m.on X = I.on X * J.on X := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [← hp.mul_eq] at hx
    obtain ⟨c,hc⟩ := (Frac.mem_mul.mp hx).vcover
    apply hd.of_locally
    refine c.covering.locally (fun i P p => ?_)
    rw [← U.pull_pull, ← U.extend_extend]
    apply U.mem_extend
    rw [U.extend_mul, ← hp.flat_extend hs hd hm (c.vflat i).flat,
      ← hp.symm.flat_extend hs hd hm (c.vflat i).flat]
    exact hc i
  · rw [← hp.mul_eq]; exact Frac.mul_le_on_mul ..

/-- Automatic generation. -/
theorem generatedAt (hp : InversePair m I J) (hs : m ≤ 1)
    (hd : U.HasDense X) (hm : m.GeneratedAt X) : I.GeneratedAt X where
  le := le_rfl
  gen f := via_absorb hp hm f (fun _ _ => by
    rw [mul_dense hp hs hd hm]
    exact Display.Patch.loc_absorb hp hs _)

/-- Pointwise inverse pair. -/
theorem pointwise (hp : InversePair m I J) (hs : m ≤ 1)
    (hd : U.HasDense X) (hm : m.GeneratedAt X) :
    InversePair (m.on X) (I.on X) (J.on X) where
  fst := by
    rw [← (hm.generated.mul (hp.generatedAt hs hd hm).generated).eq_dense hd, hp.fst]
  snd := by
    rw [← (hm.generated.mul (hp.symm.generatedAt hs hd hm).generated).eq_dense hd, hp.snd]
  mul_eq := (mul_dense hp hs hd hm).symm

end InversePair

variable [IsSite D]

theorem IsInvertible.generatedAt (h : IsInvertible m I) (hs : m ≤ 1)
    (hd : U.HasDense X) (hm : m.GeneratedAt X) : I.GeneratedAt X := by
  obtain ⟨_,hp⟩ := h.exists_pair
  exact hp.generatedAt hs hd hm

theorem IsInvertible.generatedAt_frac {m : D.Eqn} (h : IsInvertible (m.frac U) I)
    (hd : U.HasDense X) : I.GeneratedAt X :=
  h.generatedAt m.frac_le_one hd (m.frac_generatedAt ..)

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
