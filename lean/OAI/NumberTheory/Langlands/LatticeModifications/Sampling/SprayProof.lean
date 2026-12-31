module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Spray
public import OAI.NumberTheory.Langlands.AG.FiniteRoot
import OAI.NumberTheory.Langlands.AG.ChartedDimension
import OAI.NumberTheory.Langlands.AG.ZMT
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.IntegralChart
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

/-!
# Local horizontal model for an isolated projection

Factor through a finite type algebra by forgetting roots, apply ZMT,
shrink further to discard components not meeting the site. The dimension
assumption makes every remaining component dominant. Take as model
the image of the finite algebra after localizing.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SprayProof

open _root_.CategoryTheory Wall AG Space

section

variable {k : Type} [Field k] {A B C R : CommAlgCat.{0} k} {d : ℕ}

private lemma dominant {a : A ⟶ B} {b : B ⟶ R} {g : A ⟶ C} {i : C ⟶ B}
    {r : C} (e : g ≫ i = a)
    (ha : a.hom.toRingHom.FiniteType)
    (hb : IsHomeomorph (ptMap (Spec.map b)))
    (hg : g.hom.toRingHom.Finite) (hi : Clears i r)
    (lfe : LocallyFiniteExpansion (toPt (Spec A)))
    [IsDomain A] (dim : ringKrullDim A = d)
    (y : (Spec R).Pt) (dy : dimCl y = d)
    (nr : b.hom (i.hom r) ∉ (ptSpec R y).asIdeal) {t : A} (nt : t ≠ 0) :
    (a ≫ b).hom t ∉ (ptSpec R y).asIdeal := by
  have ig := ((proper_spec _).mpr hg).universallyClosed.integralMap (affine_spec _)
  obtain ⟨u, hu⟩ := in_awayRange (s := i.hom r) (x := ptMap (Spec.map b) y)
    (by rw [ptSpec_ptMap]; exact nr)
  have lb : LocallyFiniteExpansion (toPt (Spec B)) :=
    (LocallyFiniteType.locallyFiniteExpansion ((finiteType_spec _).mpr ha).locallyFiniteType).comp lfe
  have dd : dimCl (ptMap (Spec.map (a ≫ b)) y) = dimCl y := by
    rw [← dimCl_of_homeo (hb.homeomorph _) y]
    change _ = dimCl (ptMap (Spec.map b) y)
    rw [Spec.map_comp, ptMap_comp, ← hu,
      (openImm_toAway _).etale.dimCl_eq lb u, ← e, Spec.map_comp, ptMap_comp,
      ig.dimCl_eq lfe, ← ptMap_comp]
    exact hi.openImm.etale.dimCl_eq (ig.locallyFiniteExpansion.comp lfe) _
  rw [dy, dimCl_spec, ptSpec_ptMap] at dd
  have eq : primeMap (a ≫ b) (ptSpec R y) = ⊥ := by
    by_contra n
    have hlt := Order.coheight_strictAnti (bot_lt_iff_ne_bot.mpr n) (by rw [dd]; simp)
    rw [dd, ← WithBot.coe_lt_coe, Order.coheight_bot_eq_krullDim] at hlt
    exact dim.not_gt hlt
  intro h
  change t ∈ (primeMap _ _).asIdeal at h
  rw [eq] at h
  exact nt h

/-- Avoid components not passing through the point. -/
private lemma avoid (h : HasDimAtlas (Spec R)) (x : (Spec R).Pt) :
    ∃ t, t ∉ (ptSpec R x).asIdeal ∧ ∀ y, IsMin y → t ∉ (ptSpec R y).asIdeal → y ⤳ x := by
  obtain ⟨T, ht, e⟩ := h.finite_dense isClosed_univ
  let S := {y ∈ T | ¬ y ⤳ x}
  let C := ⋃ y ∈ S, closure {y}
  have hc : IsClosed C := (ht.sep _).isClosed_biUnion (fun _ _ => isClosed_closure)
  have hx : x ∈ Cᶜ := by
    intro m
    obtain ⟨y, ys, xy⟩ := Set.mem_iUnion₂.mp m
    exact ys.2 (pt_le_iff.mpr xy)
  obtain ⟨_, ⟨t, rfl⟩, xt, ht'⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (Set.mem_image_of_mem (ptSpec R) hx) ((ptSpec R).isOpenMap _ hc.isOpen_compl)
  refine ⟨t, xt, fun y hy yt => ?_⟩
  obtain ⟨_, cy, eq⟩ := ht' yt
  obtain rfl := (ptSpec R).injective eq
  rename_i y
  rw [← Set.biUnion_of_singleton T, ht.closure_biUnion] at e
  obtain ⟨z, zt, zy⟩ := Set.mem_iUnion₂.mp (e ▸ Set.mem_univ y)
  by_contra n
  exact cy (Set.mem_iUnion₂.mpr ⟨z, ⟨zt, fun zx => n ((hy (pt_le_iff.mpr zy)).trans zx)⟩, zy⟩)

private lemma horizontal [IsReduced R] {r a c : R}
    (ha : ∀ y, IsMin y → r ∉ (ptSpec R y).asIdeal → a ∉ (ptSpec R y).asIdeal)
    (e : algebraMap _ (Localization.Away r) (a * c) = 0) :
    algebraMap _ (Localization.Away r) c = 0 := by
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq r (e.trans (map_zero _).symm)
  rw [mul_zero] at hn
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers r)]
  refine ⟨⟨r, Submonoid.mem_powers _⟩, IsNilpotent.eq_zero ?_⟩
  change IsNilpotent (r * c)
  rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
  intro I hI
  obtain ⟨y, hy, le⟩ := pt_exists_isMin_scheme ((ptSpecOrder R).symm ⟨I, hI⟩)
  have ly : (ptSpec R y).asIdeal ≤ I :=
    ((ptSpecOrder R).le_symm_apply (x := y)).mp le
  apply ly
  by_cases hr : r ∈ (ptSpec R y).asIdeal
  · exact Ideal.mul_mem_right _ _ hr
  · refine Ideal.mul_mem_left _ _ (((ptSpec R y).isPrime.mem_or_mem ?_).resolve_left
      (ha _ hy hr))
    exact ((ptSpec R y).isPrime.mem_or_mem (hn.symm ▸ Ideal.zero_mem _)).resolve_left
      (fun h => hr ((ptSpec R y).isPrime.mem_of_pow_mem n h))

/-- Every element up to a Frobenius power and powers of a distinguished element. -/
private def Capture (p : ℕ) (i : C ⟶ R) (r : C) : Prop :=
  ∀ t : R, ∃ (e n : ℕ) (c : C), i.hom c = t ^ p ^ e * i.hom r ^ n

private lemma capture {i : C ⟶ B} {b : B ⟶ R} {r : C} (hi : Clears i r)
    {p : ℕ} (hb : RootedIn p b) : Capture p (i ≫ b) r := by
  intro t
  obtain ⟨e, v, h⟩ := hb.pow t
  obtain ⟨c, n, g⟩ := hi.clears v
  refine ⟨e, n, c, ?_⟩
  change b.hom (i.hom c) = _ * b.hom (i.hom r) ^ n
  rw [g, map_mul, h, map_pow, mul_comm]

private lemma grow {p : ℕ} {i : C ⟶ R} {r : C} (h : Capture p i r) (s : C) :
    Capture p i (r*s) := by
  intro t
  obtain ⟨e, n, c, g⟩ := h t
  exact ⟨e, n, c*s^n, by rw [map_mul, map_pow, g, map_mul, mul_pow, mul_assoc]⟩

end

variable {G : Ground}
variable {A C R : CommAlgCat.{0} G.k}

private lemma make [IsReduced R] (g : A ⟶ C) (i : C ⟶ R) (r : C)
    (hg : g.hom.toRingHom.Finite)
    (dom : ∀ y, IsMin y → i.hom r ∉ (ptSpec R y).asIdeal →
      ∀ a, a ≠ 0 → (g ≫ i).hom a ∉ (ptSpec R y).asIdeal)
    (h : Capture G.p i r) :
    ∃ s : Spray G (g ≫ i).hom, s.r = i.hom r := by
  let t := i.hom r
  let v := (i ≫ toAway t).hom
  let u := v.rangeRestrict
  have hf := (RingHom.Finite.of_surjective u.toRingHom v.rangeRestrict_surjective).comp hg
  refine ⟨⟨t, .of _ v.range, u.comp g.hom, u r, v.range.val, fun _ => rfl, rfl,
    Subtype.val_injective, hf, ?_, ?_⟩, rfl⟩
  · rintro a ha ⟨_, c, rfl⟩ e
    apply Subtype.ext
    change algebraMap R (Localization.Away t) (i.hom c) = 0
    apply horizontal (fun y hy ht => dom y hy ht a ha)
    rw [map_mul]
    exact congrArg Subtype.val e
  · intro y
    obtain ⟨m, b, g⟩ := IsLocalization.Away.surj t y
    obtain ⟨e, n, c, k⟩ := h b
    refine ⟨e, m * G.p^e + n, u c, ?_⟩
    change _ * algebraMap R (Localization.Away t) t ^ _ =
      algebraMap R (Localization.Away t) (i.hom c)
    rw [pow_add, ← mul_assoc, pow_mul, ← mul_pow, g, k, map_mul, map_pow, map_pow]

private lemma spray [FiniteRoot G.k] [ChartDimAPI G.k]
    [IsDomain A] {d : ℕ} (dim : ringKrullDim A = d)
    (lfe : LocallyFiniteExpansion (toPt (Spec A)))
    (hR : PerfectQP (Spec R)) {f : A ⟶ R} {x : (Spec R).Pt}
    (hx : ThinAt (Spec.map f) x)
    (pure : ∀ y, IsMin y → y ⤳ x → HasDim y d) :
    ∃ s : Spray G f.hom, s.r ∉ (ptSpec R x).asIdeal := by
  obtain ⟨B, a, b, rfl, ha, hb⟩ := FiniteRoot.factor G.p hR.charted f
  rw [Spec.map_comp] at hx
  have hh := hb.perfectEquiv.isHomeomorph
  obtain ⟨C, g, i, r, rfl, hg, hi, nr⟩ := (hx.image hh.isOpenMap).zmt ha
  rw [ptSpec_ptMap] at nr
  rw [Category.assoc]
  let v := i ≫ b
  change v.hom r ∉ (ptSpec R x).asIdeal at nr
  obtain ⟨t, nt, hit⟩ := avoid hR.charted.hasDimAtlas x
  have cap := capture hi hb
  obtain ⟨e, n, c, eq⟩ := cap t
  have eq' : v.hom (r*c) = t ^ G.p ^ e * v.hom r ^ (n+1) := by
    rw [map_mul, pow_succ, ← mul_assoc, mul_comm (v.hom r)]
    exact congrArg (· * _) eq
  have := reduced_spec_iff.mp hR.charted.reduced
  have good (p : PrimeSpectrum R) : v.hom (r*c) ∉ p.asIdeal ↔
      t ∉ p.asIdeal ∧ v.hom r ∉ p.asIdeal := by
    rw [eq', p.isPrime.mul_mem_iff_mem_or_mem,
      p.isPrime.pow_mem_iff_mem _ (pow_pos (Fact.out : G.p.Prime).pos _),
      p.isPrime.pow_mem_iff_mem _ (Nat.succ_pos n), not_or]
  obtain ⟨s, hs⟩ := make g v (r*c) hg (by
    intro y hy h a ne
    obtain ⟨ht, hr⟩ := (good _).mp h
    have d := (hasDim_natCast ..).mp (pure y hy (hit y hy ht))
    exact dominant rfl ha hh hg hi lfe dim y d hr ne) (grow cap c)
  exact ⟨s, hs.symm ▸ (good _).mpr ⟨nt, nr⟩⟩

public theorem api (G : Ground) [ChartDimAPI G.k] [FiniteRoot G.k] : SprayAPI G := by
  constructor
  intro ι _ R hp f x hi h
  let A := CommAlgCat.of G.k (MvPolynomial ι G.k)
  have : IsDomain A := inferInstanceAs (IsDomain (MvPolynomial ..))
  have d : ringKrullDim A = Nat.card ι := by
    change ringKrullDim (MvPolynomial ..) = _
    simp
  have ft : LocallyFiniteType (Spec.map (fromBase A)) :=
    locally_spec.mpr (RingHom.finiteType_algebraMap.mpr
      (inferInstanceAs (Algebra.FiniteType G.k (MvPolynomial ι G.k))))
  have l : LocallyFiniteType (toPt (Spec A)) :=
    ft.comp ((OpenImm.of_isIso (ptIso _).inv).locally _)
  obtain ⟨s, hs⟩ := spray d (LocallyFiniteType.locallyFiniteExpansion l) hp
    (f := CommAlgCat.ofHom f) hi h
  erw [bpt, basePt, ptMap_point, ptSpec_point] at hs
  exact ⟨s, hs⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SprayProof
