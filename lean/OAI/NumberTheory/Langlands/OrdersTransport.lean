module

public import OAI.NumberTheory.Langlands.Carries
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.FracRestrict

/-!
# Comparability of products

Positive profiles suffice to check transport, by cancellation.
Transforming markings therefore yield transport for each marker. Transport
extends from the factors to the product.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands.FundamentalCurve Sites OAI.NumberTheory.Langlands.HeckeLFunctions
open scoped CompactlySupported

variable {k : Type} [CommRing k] {D E : Display k} {F : DisplayMap E D}

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Orders

section Restrict

variable {U : D.Patch} (F) [IsSite D] [IsSite E]

lemma res_prod {ι : Type} (I : ι → Frac U) (s : Finset ι) :
    (∏ i ∈ s, I i).restrict F = ∏ i ∈ s, (I i).restrict F :=
  map_prod (Frac.restrictHom F U) _ _

end Restrict

variable {P R : Type} [AddCommGroup P] [Module ℝ P] [AddCommGroup R] [Module ℝ R]


variable {L : Orders D P} {K : Orders E R} {φ : P →ₗ[ℝ] R} {s : L.S} {t : K.S}

section

variable [Lattice P] [IsOrderedAddMonoid P] [L.Law] [Lattice R] [K.Law]
variable [IsSite D] [IsSite E]

lemma transports_of_nonneg (he : K.patch t ≤ (L.patch s).restrict F)
    (h : ∀ p, L.Fits s p → 0 ≤ p → K.Fits t (φ p) ∧
      ((L.ideal s p).restrict F).image he = K.ideal t (φ p)) :
    L.Transports K F φ s t := by
  have claim (p : P) (hp : L.Fits s p) : K.Fits t (φ p) ∧
      ((L.ideal s p).restrict F).image he * K.M t = K.ideal t (φ p) := by
    obtain ⟨ha, ea⟩ := h |p| hp.abs (abs_nonneg _)
    obtain ⟨hb, eb⟩ := h (p + |p|) (hp.add hp.abs) (by
      rw [← neg_le_iff_add_nonneg']
      exact neg_le_abs p)
    rw [map_add] at hb eb
    have hf : K.Fits t (φ p) := by simpa using hb.sub ha
    refine ⟨hf, ?_⟩
    have hm := ha.ideal_add ha.neg
    rw [add_neg_cancel] at hm
    change K.M t = _ at hm
    rw [hp.ideal_add hp.abs, Frac.restrict_mul, Frac.image_mul, ea, hf.ideal_add ha] at eb
    rw [hm, ← mul_assoc, eb, mul_assoc, ← hm, hf.ideal_mul_M]
  exact ⟨fun hp => (claim _ hp).1, he, fun hp => (claim _ hp).2⟩

end

namespace Parts

variable {ι : Type} [Lattice R] [K.Law]

private lemma product_aux (I : ι → Frac (K.patch t)) (p : ι → R)
    (hp : ∀ i, K.Fits t (p i)) (h : ∀ i, I i * K.M t = K.ideal t (p i)) (s : Finset ι) :
    K.Fits t (∑ i ∈ s, p i) ∧
    (∏ i ∈ s, I i) * K.M t = K.ideal t (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Fits.zero (L := K) (s := t))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, mul_assoc, ih.2]
    refine ⟨(hp i).add ih.1, ?_⟩
    rw [(hp i).ideal_add ih.1, ← h i, mul_assoc, ih.1.M_mul_ideal]

variable [Fintype ι] {Q : ι → Type} [∀ i, AddCommGroup (Q i)] [∀ i, Module ℝ (Q i)]
variable [IsSite D] [IsSite E]

lemma transports_from (A : Parts D P Q) (f : ∀ i, Q i →ₗ[ℝ] R)
    (hφ : ∀ p, φ p = ∑ i, f i (A.proj i p)) {s : A.S}
    (h : ∀ i, (A.orders i).Transports K F (f i) (s i) t) :
    A.product.Transports K F φ s t := by
  have he : K.patch t ≤ (A.patch s).restrict F := by
    intro X
    rw [Display.Patch.restrict_on, patch, patch_on_inf]
    exact Finset.le_inf fun i _ => (h i).patch X

  have claim (p) (hp : A.product.Fits s p) : K.Fits t (φ p) ∧
      ((A.product.ideal s p).restrict F).image he * K.M t = K.ideal t (φ p) := by
    rw [hφ, product_ideal, res_prod, image_prod]
    refine product_aux _ _ (fun i => (h i).fit (hp i)) (fun i => ?_) _
    rw [Frac.restrict_image, Frac.image_image]
    exact (h i).ideal (hp i)
  exact ⟨fun hp => (claim _ hp).1, he, fun hp => (claim _ hp).2⟩

lemma comparable_from [Lattice P] [∀ i, Lattice (Q i)] (A : Parts D P Q)
    (f : ∀ i, Q i →ₗ[ℝ] R)
    (hm : Monotone φ)
    (hφ : ∀ p, φ p = ∑ i, f i (A.proj i p))
    (h : ∀ i, (A.orders i).Comparable K F (f i)) :
    A.product.Comparable K F φ where
  mono := hm
  transports s := by
    choose t ht using fun i => (h i).transports (s i)
    exact ⟨Finset.univ.sup t, A.transports_from f hφ fun i =>
      (ht i).enlarge (Finset.le_sup (Finset.mem_univ i))⟩

end Parts

end OAI.NumberTheory.Langlands.HeckeLFunctions.Orders

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Marks

open TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Marks X D} {N : Marks Y E} {U : Set X} {V : Set Y}

private lemma bzero (s : Compacts X) : Pattern.bulge s 0 = Pattern.baseOn s := by
  refine Pattern.ext' ?_ (fun _ => max_self _)
  simp [Pattern.baseOn]

lemma transforms_of_eq {N : Marks X E} (he : M.restrict F = N) :
    M.Transforms N F (LinearMap.id (M := CcOn U)) := by
  subst N
  exact ⟨fun _ _ => id, fun s => ⟨s, fun _ _ hp => ⟨hp, rfl⟩⟩⟩

lemma Transforms.comparable [IsSite D] [IsSite E]
    {φ : CcOn U →ₗ[ℝ] CcOn V}
    (h : M.Transforms N F φ)
    (hM : M.Fracs) (hN : N.Fracs) :
    (M.ordersOn U).Comparable (N.ordersOn V) F φ where
  mono := h.mono
  transports s := by
    let := hM.ordersOn_law U
    let := hN.ordersOn_law V
    obtain ⟨t, ht⟩ := h.bulge s
    have he : N.patch t.val = (M.patch s.val).restrict F := by
      have he' := (ht 0 le_rfl (Orders.Fits.zero (L := M.ordersOn U))).2
      rw [map_zero, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, bzero, bzero] at he'
      exact congrArg Display.Eqn.patch he'.symm
    refine ⟨t, Orders.transports_of_nonneg he.le (fun p hp hp₀ => ?_)⟩

    obtain ⟨hs, he'⟩ := ht p hp₀ hp
    refine ⟨hs, ?_⟩
    change ((M.frac s.val p.val).restrict F).image he.le = N.frac t.val (φ p).val
    rw [hM.frac_nonneg hp hp₀, hN.frac_nonneg hs (h.nonneg hp₀),
      Frac.restrict_frac, Frac.image_frac, he']

lemma comparable_from_full {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
    {L : Orders E P} {φ : CcOn (Set.univ : Set X) →ₗ[ℝ] P}
    (h : (M.ordersOn Set.univ).Comparable L F φ) :
    M.orders.Comparable L F (φ.comp (ccFull X)) where
  mono := fun _ _ hp => h.mono hp
  transports s := by
    obtain ⟨t, ht⟩ := h.transports ⟨s, Set.subset_univ _⟩
    exact ⟨t, fun {p} hp => ht.fit (p := ccFull X p) hp, ht.patch,
      fun {p} hp => ht.ideal (p := ccFull X p) hp⟩

lemma comparable_to_full {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
    {L : Orders D P} {φ : P →ₗ[ℝ] CcOn (Set.univ : Set Y)}
    (h : L.Comparable (N.ordersOn Set.univ) F φ) :
    L.Comparable N.orders F ((CcOn Set.univ).subtype.comp φ) where
  mono := fun _ _ hp => h.mono hp
  transports s := by
    obtain ⟨t, ht⟩ := h.transports s
    exact ⟨t.val, ht.fit, ht.patch, ht.ideal⟩

lemma comparable_of_eq [IsSite D] [IsSite E]
    {N : Marks X E} (he : M.restrict F = N)
    (hM : M.Fracs) (hN : N.Fracs) :
    M.orders.Comparable N.orders F LinearMap.id :=
  comparable_to_full (comparable_from_full
    ((transforms_of_eq he).comparable hM hN))

end OAI.NumberTheory.Langlands.FundamentalCurve.Marks

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Permission.Marking

variable {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y]
variable {P : Permission Z} {M : P.Marking Y D}
variable [IsSite D] [IsSite E]

lemma comparable_from {R : Type} [AddCommGroup R] [Module ℝ R] [Lattice R]
    {K : Orders E R} [K.Law] {φ : P.Dvs Y →ₗ[ℝ] R}
    (hm : Monotone φ)
    (h : ∀ i, (M.parts.orders i).Comparable K F (φ.comp (i.incl Y))) :
    M.orders.Comparable K F φ := by
  refine M.parts.comparable_from _ hm (fun p => ?_) h
  simp only [LinearMap.comp_apply, ← map_sum]
  exact congrArg _ (Marker.sum_incl_proj p).symm

lemma comparable_of_eq {N : P.Marking Y E} (he : ∀ i, (M i).restrict F = N i)
    (hM : ∀ i, (M i).Fracs) (hN : ∀ i, (N i).Fracs) :
    M.orders.Comparable N.orders F LinearMap.id := by
  let := N.orders_law hN
  exact comparable_from (fun _ _ => id) (fun i => N.comparable_to_marker hN i
    ((Marks.transforms_of_eq (he i)).comparable (hM i) (hN i)))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Permission.Marking

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.Carries

open CategoryTheory Context

variable {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y] [Group Z]
variable {P Q : Permission Z}
variable {F : Frame k Z} [F.Vertical] {sep : Bool}
variable {M : Marks Y (F.stage sep (free Z 1))} {N : Marks Z (F.stage sep (free Z 2))}

lemma comparable {f : P ⟶ Q} {φ : Q.Dvs Y →ₗ[ℝ] P.Dvs Y}
    (h : F.Carries sep M N f φ)
    (hP : ∀ j, (F.powerMarking sep M N P j).Fracs)
    (hQ : ∀ i, (F.powerMarking sep M N Q i).Fracs) :
    (F.powerOrders sep M N Q).Comparable (F.powerOrders sep M N P) (F.sub sep f.sub) φ := by
  let := (F.powerMarking sep M N P).orders_law hP
  apply Permission.Marking.comparable_from h.mono
  intro i
  obtain ⟨j, ψ, -, hψ, he⟩ := h i
  rw [show φ.comp (i.incl Y) = (j.incl Y).comp ψ from LinearMap.ext he]
  exact (F.powerMarking sep M N P).comparable_to_marker hP j (hψ.comparable (hQ i) (hP j))

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.Carries
