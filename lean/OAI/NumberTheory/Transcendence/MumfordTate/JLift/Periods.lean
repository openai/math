module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.Constants
import OAI.NumberTheory.Transcendence.Deep.Fontaine.Invariants
import OAI.NumberTheory.Transcendence.Groups.Group.Localization

/-!
# Matrix periods and fixed coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open Matrix hiding mul_inv_rev
open Arith.Local

variable {p : ℕ} [Fact p.Prime] {B : Subalgebra ℚ_[p] (BD p)}
  {n : Type} [DecidableEq n] [Fintype n]
  {H : Subgroup (GQp p)}

local notation "gm" => GeneralLinearGroup.map
local notation "D" => BD p
local notation "incQ" => (algebraMap ℚ_[p] D)
local notation "incB" => (algebraMap (Qpbar p) D)

namespace GLIn

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

lemma val (A : Subalgebra R S) (x : GL n A) : GLIn A (gm A.val.toRingHom x) :=
  ⟨fun i j => (x.val i j).property, fun i j => ((x⁻¹).val i j).property⟩

lemma range {A : Subalgebra R S} {x : GL n S} (hx : GLIn A x) :
    x ∈ (gm A.val.toRingHom).range := by
  apply Groups.exists_GL_map _ Subtype.val_injective
  rintro ⟨_ | _,i,j⟩
  · exact ⟨⟨_,hx.1 i j⟩,rfl⟩
  · exact ⟨⟨_,hx.2 i j⟩,rfl⟩

lemma mono {A A' : Subalgebra R S} {x : GL n S} (hx : GLIn A x) (le : A ≤ A') : GLIn A' x :=
  ⟨fun i j => le (hx.1 i j), fun i j => le (hx.2 i j)⟩

lemma mul {A : Subalgebra R S} {x y : GL n S} (hx : GLIn A x) (hy : GLIn A y) :
    GLIn A (x*y) := by
  obtain ⟨_,rfl⟩ := hx.range
  obtain ⟨_,rfl⟩ := hy.range
  rw [← map_mul]
  exact val ..

omit [Algebra R S] in
lemma inv {A : Set S} {x : GL n S} (hx : GLIn A x) : GLIn A x⁻¹ :=
  ⟨hx.2, by simpa only [inv_inv] using hx.1⟩

lemma field {F K : Type*} [Field F] [Field K] [Algebra F K]
    {A : IntermediateField F K} {x : GL n K} (hx : ∀ i j, x.val i j ∈ A) :
    GLIn A x := by
  let y : Matrix n n A := of (fun i j => ⟨_,hx i j⟩)
  have e : algebraMap A K y.det = x.val.det := RingHom.map_det _ _
  have u : IsUnit y := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun h =>
    ((isUnit_iff_isUnit_det _).mp x.isUnit).ne_zero (by rw [← e,h,map_zero]))
  rw [show x = gm (algebraMap A K) u.unit from Units.ext rfl]
  exact val A.toSubalgebra u.unit

end GLIn

def IsPeriod (ρ : H → GL n ℚ_[p]) (x : GL n D) : Prop :=
  ∀ g : H, gm incQ (ρ g) * gm (BD.act g.val).toRingHom x = x

def fixedHull (B : Subalgebra ℚ_[p] D) (H : Subgroup (GQp p)) : Subalgebra ℚ_[p] D :=
  B ⊔ (IsScalarTower.toAlgHom ℚ_[p] (IntermediateField.fixedField H) D).range

lemma le_fixedHull : B ≤ fixedHull B H := le_sup_left

lemma fixedHull_le : fixedHull B H ≤ enlarge B :=
  sup_le (le_enlarge B) (by rintro _ ⟨a,rfl⟩; exact alg_mem_enlarge B a.val)

open IntermediateField

lemma fixedEq (ho : IsOpen (H : Set (GQp p))) : (fixedField H).fixingSubgroup = H :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen ho⟩

lemma fixedFinite (ho : IsOpen (H : Set (GQp p))) :
    FiniteDimensional ℚ_[p] (fixedField H) :=
  (InfiniteGalois.isOpen_iff_finite _).mp (by rwa [fixedEq ho])

lemma BD.mem_fixedField (ho : IsOpen (H : Set (GQp p))) {x : D}
    (hx : ∀ g : H, BD.act g.val x = x) :
    ∃ a : fixedField H, algebraMap _ D a = x := by
  have := fixedFinite ho
  apply BD.mem_of_fixed
  rw [fixedEq ho]
  exact fun g hg => hx ⟨g,hg⟩

lemma fixed_mem_hull (ho : IsOpen (H : Set (GQp p))) {x : D}
    (hx : ∀ g : H, BD.act g.val x = x) :
    x ∈ fixedHull B H :=
  (show (IsScalarTower.toAlgHom ℚ_[p] (fixedField H) D).range ≤ fixedHull B H from
    le_sup_right) (BD.mem_fixedField ho hx)

lemma ConstRegular.fixed (h : ConstRegular B) (ho : IsOpen (H : Set (GQp p))) {x : D}
    (hb : x ∈ B) (hx : ∀ g : H, BD.act g.val x = x) :
    ∃ a : Qpbar p, a ∈ unram p ∧ a ∈ fixedField H ∧ incB a = x := by
  obtain ⟨a,rfl⟩ := BD.mem_fixedField ho hx
  exact ⟨a.val,h.noRam _ (mem_fracB hb),a.property,rfl⟩

variable {ρ : H → GL n ℚ_[p]} {x y : GL n (BD p)}

lemma IsPeriod.ratio (hx : IsPeriod ρ x) (hy : IsPeriod ρ y) (g : H) :
    gm (BD.act g.val).toRingHom (x⁻¹*y) = x⁻¹*y := by
  rw [map_mul,map_inv, eq_inv_mul_iff_mul_eq.mpr (hx g), eq_inv_mul_iff_mul_eq.mpr (hy g)]
  simp [mul_assoc]

lemma IsPeriod.ratio_hull (hx : IsPeriod ρ x) (hy : IsPeriod ρ y)
    (ho : IsOpen (H : Set (GQp p))) :
    GLIn (fixedHull B H) (x⁻¹*y) := by
  constructor
  · exact fun i j => fixed_mem_hull ho (fun g =>
      congrArg (fun z => z.val i j) (hx.ratio hy g))
  · rw [mul_inv_rev,inv_inv]
    exact fun i j => fixed_mem_hull ho (fun g =>
      congrArg (fun z => z.val i j) (hy.ratio hx g))

lemma IsPeriod.hull_of_trivial (hx : IsPeriod ρ x) (ho : IsOpen (H : Set (GQp p)))
    (ht : BTrivial B ρ) : GLIn (fixedHull B H) x := by
  obtain ⟨z,hz,e⟩ := ht
  rw [← mul_inv_cancel_left z x]
  exact (hz.mono le_fixedHull).mul (IsPeriod.ratio_hull e hx ho)

lemma IsPeriod.enlarge_of_trivial (hx : IsPeriod ρ x) (ho : IsOpen (H : Set (GQp p)))
    (ht : BTrivial (enlarge B) ρ) : GLIn (enlarge B) x := by
  obtain ⟨z,hz,e⟩ := ht
  rw [← mul_inv_cancel_left z x]
  exact hz.mul ((IsPeriod.ratio_hull e hx ho).mono fixedHull_le)

/-- Diagonal action on the base-changed column vectors. -/
def twistCol (ρ : H → GL n ℚ_[p]) (g : H) (v : n → D) : n → D :=
  (gm incQ (ρ g)).val *ᵥ (BD.act g.val ∘ v)

lemma twistCol_sum {ι : Type*} [Fintype ι] (g : H) (v : ι → n → D) :
    twistCol ρ g (∑ i, v i) = ∑ i, twistCol ρ g (v i) := by
  have h : BD.act g.val ∘ (∑ i, v i) = ∑ i, BD.act g.val ∘ v i := by
    ext; simp
  simp only [twistCol,h,mulVec_sum]

lemma twistCol_smul (g : H) (z : D) (v : n → D) :
    twistCol ρ g (z • v) = BD.act g.val z • twistCol ρ g v := by
  have h : BD.act g.val ∘ (z • v) = BD.act g.val z • (BD.act g.val ∘ v) := by
    ext; simp
  rw [twistCol,h,mulVec_smul]
  rfl

lemma twistCol_mem (act : ActStable B) (g : H) {v : n → D} (hv : ∀ i, v i ∈ B) (i) :
    twistCol ρ g v i ∈ B :=
  sum_mem fun j _ => mul_mem (B.algebraMap_mem _) (act g.val (hv j))

def fixedCols (B : Subalgebra ℚ_[p] D) (ρ : H → GL n ℚ_[p]) : Set (n → D) :=
  {v | (∀ i, v i ∈ B) ∧ ∀ g, twistCol ρ g v = v}

lemma period_iff_cols :
    IsPeriod ρ x ↔ ∀ j g, twistCol ρ g (x.val.col j) = x.val.col j := by
  exact ⟨fun h j g => funext fun i => congrArg (fun a => a.val i j) (h g),
    fun h g => Units.ext (Matrix.ext fun i j => congrFun (h j g) i)⟩

lemma span_cols (x : GL n D) {M : Submodule D (n → D)} (h : ∀ j, x.val.col j ∈ M) :
    ⊤ ≤ M := by
  have e : LinearMap.range x.val.mulVecLin = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    exact ⟨(x⁻¹).val *ᵥ v, by rw [mulVecLin_apply,mulVec_mulVec,Units.mul_inv,one_mulVec]⟩
  rw [← e,Matrix.range_mulVecLin,Submodule.span_le]
  exact Set.range_subset_iff.mpr h

lemma exists_period_of_span (s : ⊤ ≤ Submodule.span D (fixedCols B ρ)) :
    ∃ x : GL n D, (∀ i j, x.val i j ∈ B) ∧ IsPeriod ρ x := by
  let b' := Module.Basis.ofSpan s
  let e := Pi.basisFun D n
  let b := b'.reindex (b'.indexEquiv e)
  let x : GL n D := ⟨e.toMatrix b,b.toMatrix e,
    by rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self],
    by rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]⟩
  have mem (j) : x.val.col j ∈ fixedCols B ρ := by
    rw [show x.val.col j = b j from funext fun _ => Pi.basisFun_repr ..]
    exact Module.Basis.ofSpan_subset s (by unfold b; rw [Module.Basis.reindex_apply]; exact ⟨_,rfl⟩)
  exact ⟨x,fun i j => (mem j).1 i,period_iff_cols.mpr (fun j => (mem j).2)⟩

lemma BTrivial.span_cols (h : BTrivial B ρ) :
    ⊤ ≤ Submodule.span D (fixedCols B ρ) := by
  obtain ⟨x,hx,px⟩ := h
  refine Deep.span_cols x (fun j => Submodule.subset_span ?_)
  exact ⟨fun i => hx.1 i j, period_iff_cols.mp px j⟩

lemma BTrivial.mono (h : BTrivial B ρ) {C : Subalgebra ℚ_[p] D} (le : B ≤ C) :
    BTrivial C ρ := by
  obtain ⟨x,hx,px⟩ := h
  exact ⟨x,hx.mono le,px⟩

lemma BTrivial.of_span (reg : ConstRegular B) (s : ⊤ ≤ Submodule.span D (fixedCols B ρ))
    {U : Subgroup (GQp p)} (o : IsOpen (U : Set (GQp p))) (le : U ≤ H)
    (h : BTrivial (enlarge B) (ρ ∘ Subgroup.inclusion le)) :
    BTrivial B ρ := by
  obtain ⟨x,hx,px⟩ := exists_period_of_span s
  have px' : IsPeriod (ρ ∘ Subgroup.inclusion le) x := fun g => px (Subgroup.inclusion le g)
  have fx : GLIn (fracB B) x := GLIn.field (fun i j => mem_fracB (hx i j))
  have ex := px'.enlarge_of_trivial o h
  exact ⟨x, ⟨hx,fun i j => reg.of_frac (ex.2 i j) (fx.2 i j)⟩, px⟩

lemma exists_hull_basis (reg : ConstRegular B) (ho : IsOpen (H : Set (GQp p))) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → D),
      (∀ g : H, ∀ i, BD.act g.val (c i) = c i) ∧
      LinearIndependent reg.fracUnram c ∧
      ∀ a ∈ fixedHull B H, a ∈ Submodule.span B (Set.range c) := by
  have := fixedFinite ho
  obtain ⟨s,hs,he,hli⟩ := exists_linearIndependent (unram p)
    (fixedField H : Set (Qpbar p))
  let v (i : s) : fixedField H := ⟨i.val,hs i.property⟩
  have li : LinearIndependent ℚ_[p] v :=
    LinearIndependent.of_comp (fixedField H).val.toLinearMap
      (hli.restrict_scalars (by
        simp only [Algebra.smul_def, mul_one]
        exact (algebraMap ℚ_[p] (unram p)).injective))
  have := li.finite
  let c := incB ∘ (Subtype.val : s → _)
  refine ⟨s,Fintype.ofFinite _,c,fun g i => ?_,reg.li_right hli,?_⟩
  · change BD.act _ (incB i.val) = _
    rw [BD.act_alg,(mem_fixedField_iff _ _).mp (hs i.property) g.val g.property]; rfl
  let F := (IsScalarTower.toAlgHom ℚ_[p] (fixedField H) D).range
  have inc : fixedHull B H ≤ (Algebra.adjoin B (F : Set D)).restrictScalars ℚ_[p] :=
    sup_le (fun a ha => (Algebra.adjoin B (F : Set D)).algebraMap_mem ⟨a,ha⟩)
      (fun _ ha => Algebra.subset_adjoin (R := B) (s := (F : Set D)) ha)
  suffices m : (Algebra.adjoin B (F : Set D)).toSubmodule ≤
      Submodule.span B (Set.range c) from fun _ hx => m (inc hx)
  rw [F.adjoin_eq_span_of_eq_span B (S := (F : Set D)) (Submodule.span_eq _).symm,
    Submodule.span_le]
  rintro _ ⟨⟨a,ha⟩,rfl⟩
  change incB a ∈ Submodule.span B (Set.range c)
  have hs : a ∈ Submodule.span (unram p) s := by rw [he]; exact Submodule.subset_span ha
  clear ha
  induction hs using Submodule.span_induction with
  | mem a ha => exact Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul x a _ ha =>
    rw [Algebra.smul_def,map_mul]
    exact (Submodule.span B (Set.range c)).smul_mem ⟨_,reg.unram_mem x⟩ ha

lemma hull_span (reg : ConstRegular B) (act : ActStable B)
    (ho : IsOpen (H : Set (GQp p))) :
    Submodule.span D (fixedCols (fixedHull B H) ρ) ≤ Submodule.span D (fixedCols B ρ) := by
  obtain ⟨ι,_,c,hc,li,hull⟩ := exists_hull_basis reg ho
  rw [Submodule.span_le]
  rintro v ⟨hv,fix⟩
  choose a ha using fun j => (Submodule.mem_span_range_iff_exists_fun _).mp (hull _ (hv j))
  let w i j : D := a j i
  have hw i j : w i j ∈ B := (a j i).property
  have e : ∑ i, c i • w i = v := by
    ext j
    rw [Finset.sum_apply,← ha]
    exact Finset.sum_congr rfl (fun i _ => mul_comm (c i) (w i j))
  rw [← e]
  refine sum_mem fun i _ => (Submodule.span _ _).smul_mem _ (Submodule.subset_span ?_)
  refine ⟨hw i,fun g => funext fun j => ?_⟩
  let d k : reg.fracUnram := ⟨twistCol ρ g (w k) j - w k j,mem_fracB
    (sub_mem (twistCol_mem act _ (hw k) j) (hw k j))⟩
  refine sub_eq_zero.mp (congrArg Subtype.val (Fintype.linearIndependent_iff.mp li d ?_ i))
  have := fix g
  rw [← e, twistCol_sum] at this
  simp only [twistCol_smul,hc] at this
  replace this := sub_eq_zero.mpr (congrFun this j)
  rw [Finset.sum_apply,Finset.sum_apply, ← Finset.sum_sub_distrib] at this
  rw [← this]
  exact Finset.sum_congr rfl (fun k _ =>
    (mul_comm (d k).val (c k)).trans (mul_sub (c k) _ _))

theorem BTrivial.of_hull (reg : ConstRegular B) (act : ActStable B)
    (ho : IsOpen (H : Set (GQp p))) (h : BTrivial (fixedHull B H) ρ) :
    BTrivial B ρ :=
  BTrivial.of_span reg (h.span_cols.trans (hull_span reg act ho))
    ho le_rfl (h.mono fixedHull_le)

end OAI.NumberTheory.Transcendence.Deep
