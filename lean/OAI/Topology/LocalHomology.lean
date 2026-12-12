import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Lifting
import OAI.Topology.SingularHomology.Excision

/-!
In a compact simply connected manifold, the map from top homology to local homology at a point is
bijective. The proof uses Euclidean excision and the covering space of local filling classes.
-/

/-! ## Local homology of the real line -/

namespace OAI.Topology.LocalHomology

open Set Function _root_.Topology Filter SingularHomology SingularHomology.Chains
  SingularHomology.Prism
noncomputable section
variable (R : Type*) [CommRing R]
variable {V : Type*} [TopologicalSpace V]

def puncture (v : V) : Set V := {v}ᶜ

abbrev Punctured (v : V) := ↥(puncture v)

abbrev ModelSpace (n) := Fin n→ ℝ

private lemma preimage_puncture {W V : Type*} [TopologicalSpace W] [TopologicalSpace V] (e : V ≃ₜ W)
    (v) :
    puncture v = e ⁻¹' puncture (e v) := by
  ext; simp [puncture]

open SingularHomology.Relative

def homeomorphEquiv {W V : Type*} [TopologicalSpace W] [TopologicalSpace V] [T1Space W] (e : V ≃ₜ W)
    (v w) (eq : e v = w) (j) :
    Relative.Homology R (puncture v) j≃ₗ[R] Relative.Homology R (puncture w) j := by
 subst w; rw [preimage_puncture e]; exact ChainMap.homologyEquiv _ (quasiIso_homeomorph R _ e isOpen_compl_singleton) j

namespace PuncturedLine

abbrev Space := Punctured (0 : ℝ)

abbrev negative : Set Space := {x | x.val<0}

abbrev positive : Set Space := {x | 0<x.val}

lemma isOpen_negative : IsOpen negative := isOpen_lt continuous_subtype_val continuous_const

lemma isOpen_positive : IsOpen positive := isOpen_lt continuous_const continuous_subtype_val

lemma disjoint_halves : Disjoint negative positive :=
  Set.disjoint_left.mpr fun x h e => lt_asymm (show x.val < 0 from h) e

lemma union_halves : negative∪positive = Set.univ :=
  eq_univ_of_forall (fun x => lt_or_gt_of_ne (show x.val ≠ 0 from x.prop))

def negativeHomeomorph : ↥negative ≃ₜ (Iio (0 : ℝ)) where
 toFun x := ⟨x.val.val, x.prop⟩
 invFun x := ⟨⟨x.val, ne_of_lt x.prop⟩, x.prop⟩
 continuous_toFun:= by fun_prop
 continuous_invFun:= by fun_prop

def positiveHomeomorph : ↥positive ≃ₜ (Ioi (0 : ℝ)) where
 toFun x := ⟨x.val.val, x.prop⟩
 invFun x := ⟨⟨x.val, ne_of_gt x.prop⟩, x.prop⟩
 continuous_toFun:= by fun_prop
 continuous_invFun:= by fun_prop

private instance : ContractibleSpace (↥negative) :=
  negativeHomeomorph.contractibleSpace_iff.mpr ((convex_Iio (0 : ℝ)).contractibleSpace
      ⟨-1, show (-1 : ℝ) < 0 by norm_num⟩)

private instance : ContractibleSpace (↥positive) :=
  positiveHomeomorph.contractibleSpace_iff.mpr ((convex_Ioi (0 : ℝ)).contractibleSpace
      ⟨1, show (0 : ℝ) < 1 from zero_lt_one⟩)

private instance : Nonempty Space := ⟨⟨1, one_ne_zero⟩⟩

lemma subsingleton_of_ne_one (n : ℕ) (h : n ≠ 1) :
    Subsingleton (Relative.Homology R (puncture (0 : ℝ)) n) := by
 cases n with
 | zero=> exact subsingleton_zero ..
 | succ n=>
   cases n with
   | zero=> exact False.elim (h rfl)
   | succ n=> have x:= (connectingEquiv R (puncture (0:ℝ)) n).trans (Excision.disjointUnionEquiv R disjoint_halves isOpen_negative isOpen_positive union_halves (n+1)).symm; have : Subsingleton (SingularHomology.Homology R (↥negative) (n+1)):= subsingleton_of_contractible ..; have : Subsingleton (SingularHomology.Homology R (↥positive) (n+1)) := subsingleton_of_contractible ..; exact x.injective.subsingleton

end PuncturedLine
end

end OAI.Topology.LocalHomology

/-! ## Dimension shift in Euclidean space -/

namespace OAI.Topology.LocalHomology

open Set Function _root_.Topology Filter SingularHomology SingularHomology.Chains
  SingularHomology.Relative unitInterval
noncomputable section
namespace DimensionShift
variable (R : Type*) [CommRing R]
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev PuncturedProduct := (Punctured (0 : ℝ× V))

def slit (sign : ℝ) : Set (PuncturedProduct V) := {p| 0 < sign*p.val.1 ∨ p.val.2 ≠ 0}

omit [NormedSpace ℝ V] in
lemma isOpen_slit (sign) : IsOpen (slit V sign) :=
  (isOpen_lt continuous_const (continuous_const.mul
        (continuous_fst.comp continuous_subtype_val))).union ((isOpen_compl_singleton).preimage
      (continuous_snd.comp continuous_subtype_val))

private lemma mem_puncture {V : Type*} [Zero V] {v : ℝ×V} (e : ℝ) (h : 0 < e*v.1 ∨ v.2 ≠ 0) :
    v ∈ puncture 0 := by
  rintro (rfl : v = 0); simp at h

variable {V} {u : ℝ}

private lemma segment_mem_slit (h : u ≠ 0) (a : I) (p : ↥(slit V u)) : let v : ℝ×V := (((1-(a : ℝ))*p.val.val.1 + (a : ℝ)*u : ℝ), (1-(a : ℝ)) • p.val.val.2)
       0 < u*v.1 ∨ v.2 ≠ 0 := by
 have w : 0 < u*p.val.val.1 ∨ p.val.val.2 ≠ 0 := p.property; dsimp; have s : 0 < u*u := mul_self_pos.mpr h
 by_cases k : a = 1
 · left; subst a; simpa
 have l : 0 < 1-(a : ℝ) := sub_pos.mpr (lt_of_le_of_ne a.prop.2 (fun y => k (Subtype.ext y)))
 rcases w with w|w
 · left; rw [mul_add, mul_left_comm u _ p.val.val.1, mul_left_comm u (a : ℝ)]; exact add_pos_of_pos_of_nonneg (mul_pos l w) (mul_nonneg a.prop.1 s.le)
 exact Or.inr (smul_ne_zero l.ne' w)

variable (V)

private def pole (h : u ≠ 0) : (slit V u) :=
  ⟨⟨(u, 0), mem_puncture u (Or.inl (mul_self_pos.mpr h))⟩, Or.inl (mul_self_pos.mpr h)⟩

private def contraction (h : u ≠ 0) : Contraction (pole V h) where
 toFun p := ⟨⟨_, mem_puncture u (segment_mem_slit h p.1 p.2)⟩, segment_mem_slit h p.1 p.2⟩
 continuous_toFun:= by fun_prop
 map_zero_left x:= by ext <;> simp
 map_one_left x := by ext <;> simp [pole]

private instance contractible_upper : ContractibleSpace (↥(slit V 1)) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨_, ⟨contraction V one_ne_zero⟩⟩

private instance contractible_lower : ContractibleSpace (↥(slit V (-1))) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨_, ⟨contraction V (neg_ne_zero.mpr one_ne_zero)⟩⟩

private abbrev lowerSlit := slit V (-1)

private abbrev upperSlit := slit V 1

omit [NormedSpace ℝ V] in
private lemma cover : range (inclusion (upperSlit V))∪ lowerSlit V = univ := by
 refine eq_univ_of_forall fun p => ?_ ; rw [show range (inclusion (upperSlit V)) = (upperSlit V) from Subtype.range_coe_subtype]; change p ∈ _ ∨ _; by_cases h : p.val.2 = 0
 · have k : p.val.1≠0:= fun t=>p.property (show p.val=(0:ℝ×V) from Prod.ext t h); rcases lt_or_gt_of_ne k with k|k; right; exact Or.inl (by simp_all); left; exact Or.inl (by simp_all)
 exact Or.inl (Or.inr h)

private def overlap := inclusion (upperSlit V) ⁻¹' lowerSlit V

private def second : C(↥(upperSlit V), V) :=
  .comp ContinuousMap.snd ((inclusion (puncture (0 : ℝ× V))).comp (inclusion (upperSlit V)))

omit [NormedSpace ℝ V] in
private lemma mem_overlap (p : ↥(upperSlit V)) : p ∈ overlap V ↔ p.val.val.2 ≠ 0 := by
 constructor
 · intro h; have t : 0 < 1*p.val.val.1 ∨ p.val.val.2 ≠ 0 := p.prop; change 0 < -1*p.val.val.1 ∨ p.val.val.2 ≠ 0 at h; intro v; simp [v] at h t; linarith
 intro t; exact Or.inr t

omit [NormedSpace ℝ V] in
private lemma mapsTo_puncture : MapsTo (second V) (overlap V) (puncture 0) :=
  fun p h => (mem_overlap V p).1 h

private abbrev projection := restrictMap (overlap V) _ (second V) (mapsTo_puncture V)

private def fromProduct : C(ℝ× (Punctured (0 : V)), ↥(overlap V)) where
 toFun p := ⟨⟨⟨(p.1, p.2.val), mem_puncture 1 (Or.inr p.2.prop)⟩, Or.inr p.2.prop⟩, Or.inr p.2.prop⟩
 continuous_toFun := by fun_prop

private def height : C(↥(overlap V), ℝ) := ⟨fun p => p.val.val.val.1, by fun_prop⟩

omit [NormedSpace ℝ V] in
private lemma quasiIso_projection : (SingularHomology.inducedMap R (projection V)).QuasiIso := by
 let f := ContinuousMap.comp (fromProduct V) (ContinuousMap.prodMk (.const _ 0) (.id _)); apply Homology.quasiIso_of_homotopy_inverse R (projection V) f _ (ContinuousMap.Homotopic.refl _); refine ⟨{ toFun := fun p => fromProduct V ((p.1 : ℝ)*height V p.2, projection V p.2), continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }⟩
 · fun_prop
 · intro; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Prod.ext; exact zero_mul _; rfl
 intro; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Prod.ext; exact one_mul _; rfl

private lemma quasiIso_relative_projection :
    (Relative.inducedMap R (overlap V) _ (second V) (mapsTo_puncture V)).QuasiIso :=
  quasiIso_of_pair R _ _ (second V) (mapsTo_puncture V) (Homology.quasiIso_of_acyclic _ _)
    (quasiIso_projection R V)

private def excisionMap :=
  Relative.inducedMap R (overlap V) (lowerSlit V) (inclusion (upperSlit V)) (fun _ h => h)

omit [NormedSpace ℝ V] in
private lemma quasiIso_excisionMap : (excisionMap R V).QuasiIso :=
  Relative.excision R _ (isOpen_slit ..) ((isOpen_slit V 1).isOpenEmbedding_subtypeVal) (cover V)

def shiftEquiv (n) :
    Relative.Homology R (puncture (0 : ℝ× V)) (n+2)≃ₗ[R] Relative.Homology R (puncture (0 : V))
      (n+1) :=
    ((connectingEquiv R _ n).trans (LinearEquiv.ofBijective _ (bijective_projection R
            (lowerSlit V) n))).trans ((ChainMap.homologyEquiv _ (quasiIso_excisionMap R V)
          (n+1)).symm.trans (ChainMap.homologyEquiv _ (quasiIso_relative_projection R V) (n+1)))

def lineHomeomorph : ModelSpace 1≃ₜ ℝ where
 toFun x := x 0
 invFun x _ := x
 left_inv x := funext (fun i => by dsimp; rw [Subsingleton.elim i 0])
 continuous_toFun:= by fun_prop
 continuous_invFun:= by fun_prop

def splitCoordinate (n : ℕ) : ModelSpace (n+1)≃ₜ (ℝ × ModelSpace n) where
 toFun v := (v 0, fun i => v i.succ)
 invFun p := Fin.cons p.1 p.2
 left_inv v:= by funext k; cases k using Fin.cases <;> simp
 right_inv p:= by simp
 continuous_toFun:= by fun_prop
 continuous_invFun:= by apply Continuous.finCons; exact continuous_fst; exact continuous_snd

private lemma splitCoordinate_zero (n) : splitCoordinate n 0 = 0 := rfl

instance pathConnected_puncture (n : ℕ) :
    PathConnectedSpace (Punctured (0 : ModelSpace (n+2))) := by
 apply isPathConnected_iff_pathConnectedSpace.mp; refine isPathConnected_compl_singleton_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank ?_) _; simp

lemma subsingleton_off_dimension (n j) (h : j ≠ n+1) :
    Subsingleton (Relative.Homology R (puncture (0 : ModelSpace (n+1))) j) := by
 induction n generalizing j with
 | zero=> have := PuncturedLine.subsingleton_of_ne_one R j h; exact (homeomorphEquiv R lineHomeomorph 0 0 rfl j).injective.subsingleton
 | succ n ih=>
   cases j with
   | zero=> exact subsingleton_zero ..
   | succ j=> cases j with
      | zero=> exact subsingleton_one ..
      | succ j=> have := ih (j+1) (by omega); exact ((homeomorphEquiv R (splitCoordinate (n+1)) 0 0 (splitCoordinate_zero _) _).trans (shiftEquiv R _ j)).injective.subsingleton

end DimensionShift
end

end OAI.Topology.LocalHomology

/-! ## Local homology in a chart -/

namespace OAI.Topology.LocalHomology

open Set Function _root_.Topology Filter SingularHomology SingularHomology.Chains
  SingularHomology.Relative Metric unitInterval
noncomputable section
variable (R : Type*) [CommRing R]
namespace RadialExpansion
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}
 {K : Set V} {r : ℝ}

def expand (x y : V) (a : ℝ) := x+(1+a) • (y-x)

lemma dist_expand (x y : V) {a : ℝ} (h : 0 ≤ a) : dist (expand x y a) x = (1+a)*dist y x := by
 rw [expand, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
     abs_of_nonneg (by linarith), dist_eq_norm]

lemma expand_ne_center {y : V} (h : y ≠ x) {a : ℝ} (u : 0 ≤ a) : expand x y a ≠ x :=
  dist_pos.mp (by rw [dist_expand x y u]; exact mul_pos (by linarith) (dist_pos.mpr h))

lemma expand_notMem (p : Convex ℝ K) (t : x ∈ K) (y : V) (v : y ∉ K) {a : ℝ} (u : 0 ≤ a) :
    expand x y a ∉ K := by
 intro h; let s := 1+a; have s1 : 1≤ s:= by dsimp [s]; linarith
 have e := p.lineMap_mem t h (show s⁻¹ ∈ Icc 0 1 from ⟨by positivity, inv_le_one_of_one_le₀ s1⟩)
 apply v; convert e using 1; rw [AffineMap.lineMap_apply_module', expand, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (by dsimp [s]; positivity), one_smul, sub_add_cancel]

def scale (r : ℝ) (y : Punctured x) := r / dist y.val x

omit [NormedSpace ℝ V] in
@[fun_prop] lemma continuous_scale (r : ℝ) (x : V) : Continuous (scale (x := x) r) := by
 unfold scale; apply Continuous.div (by fun_prop) (by fun_prop); intro y; exact (dist_ne_zero.mpr y.prop)

omit [NormedSpace ℝ V] in
lemma scale_nonneg (w : 0 < r) (y : Punctured x) : 0 ≤ scale r y := div_nonneg w.le dist_nonneg

variable (w : 0 < r)

include w in
private lemma expand_scale_notMem (q : K ⊆ ball x r) (y : Punctured x) :
    expand x y.val (scale r y) ∉ K := fun e => by
 have h := q e; rw [mem_ball, dist_expand _ _ (scale_nonneg w y), scale, add_mul, div_mul_cancel₀ _ (dist_ne_zero.mpr y.prop), one_mul] at h; exact (not_lt_of_ge (by linarith [dist_nonneg (x := y.val) (y := x)])) h

def pushOut (q : K ⊆ ball x r) : C(Punctured x, ↥(Kᶜ : Set V)) where
 toFun y := ⟨_, expand_scale_notMem w q y⟩
 continuous_toFun:= by dsimp [expand,add_comm x]; fun_prop

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private lemma compl_subset_puncture (h : x ∈ K) : Kᶜ ⊆ puncture x :=
  compl_subset_compl.mpr (singleton_subset_iff.mpr h)

include w in
lemma quasiIso_inclusion (q : K ⊆ ball x r) (p : Convex ℝ K) (t : x ∈ K) :
    (SingularHomology.inducedMap R (restrictMap _ _ (ContinuousMap.id V)
          (compl_subset_puncture t))).QuasiIso := by
 let f := restrictMap _ _ (ContinuousMap.id V) (compl_subset_puncture t); let g := pushOut w q; apply Homology.quasiIso_of_homotopy_inverse R f g
 · refine ⟨{ toFun y := ⟨expand x y.2.val ((1-(y.1 : ℝ))*scale r (f y.2)), expand_notMem p t _ y.2.prop (mul_nonneg (unitInterval.one_minus_nonneg _) (scale_nonneg w (f y.2)))⟩
             continuous_toFun := ?_
             map_zero_left := ?_
             map_one_left := ?_ }⟩
   · dsimp [expand, add_comm x]; fun_prop
   · intro z; apply Subtype.ext; change expand x z.val (_*_) = expand x z.val _; simp
   intro z; apply Subtype.ext; simp [expand, add_comm x]
 refine ⟨{ toFun y := ⟨expand x y.2.val ((1-(y.1 : ℝ))*scale r y.2), expand_ne_center y.2.prop (mul_nonneg (unitInterval.one_minus_nonneg _) (scale_nonneg w y.2))⟩
           continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }⟩
 · dsimp [expand, add_comm x]; fun_prop
 · intro z; apply Subtype.ext; change expand x z.val (_*_) = expand x z.val _; simp
 intro z; apply Subtype.ext; simp [expand, add_comm x]

lemma quasiIso_relative (k : IsCompact K) (p : Convex ℝ K) (t : x ∈ K) :
    (Subcomplex.quotientMapOfLE (supportedComplex_mono (R := R)
          (compl_subset_puncture t))).QuasiIso := by
 obtain ⟨r,hr⟩:= k.isBounded.subset_ball x; have w : 0<r:=by simpa using hr t
 rw [← Relative.inducedMap_id]; exact quasiIso_of_pair R Kᶜ _ (ContinuousMap.id _) (compl_subset_puncture t) (Homology.quasiIso_of_acyclic R _) (quasiIso_inclusion R w hr p t)

end RadialExpansion

variable (X : Type*) [TopologicalSpace X] (n : ℕ)

abbrev EuclideanChart := {f : C(ModelSpace n, X) // IsOpenEmbedding f}

def HasCharts : Prop := ∀ x : X, ∃ f : EuclideanChart X n, x ∈ range f.val

abbrev HomologyWithSupport (K : Set X) (j) := Relative.Homology R Kᶜ j

variable {X n}
variable (f : EuclideanChart X n) {A B : Set X}
namespace HomologyWithSupport
variable [T1Space X]

def pointEquiv (x : ModelSpace (n+1)) (j) :
    Relative.Homology R {x}ᶜ j ≃ₗ[R] Relative.Homology R (puncture (0 : ModelSpace (n+1))) j :=
  (homeomorphEquiv R (Homeomorph.addRight x) 0 x (zero_add _) _).symm

omit [T1Space X] in
private theorem chart_cover {K : Set X} (h : K ⊆ range f.val) : range f.val ∪ Kᶜ = Set.univ :=
  eq_univ_of_forall (fun x => by by_cases e : x ∈ K; exact Or.inl (h e); exact Or.inr e)

variable {R}

private def chartMap (K : Set X) :
    ChainMap (Relative.complex R (f.val ⁻¹' Kᶜ)) (Relative.complex R Kᶜ) :=
  Relative.inducedMap _ _ _ f.val (fun _ h => h)

variable (R)

omit [T1Space X] in
private lemma quasiIso_chartMap (p : IsClosed A) (k : A ⊆ range f.val) :
    (chartMap (R := R) f A).QuasiIso :=
  excision R _ p.isOpen_compl f.prop (chart_cover _ k)

variable {R}

omit [T1Space X] in
private lemma chartMap_natural (_h : B ⊆ A) (w) (h0 : f.val ⁻¹' Aᶜ ⊆ f.val ⁻¹' Bᶜ) :
    (chartMap f B).comp (Subcomplex.quotientMapOfLE (supportedComplex_mono h0)) =
      (Subcomplex.quotientMapOfLE (R := R) w).comp (chartMap f A) := by
 apply ChainMap.ext; funext i; apply LinearMap.ext; intro x; obtain ⟨y, rfl⟩ := (supportedComplex R _).shortExact.surjective i x; rfl

variable (R)

omit [T1Space X] in
theorem quasiIso_of_chart (f : EuclideanChart X n) (k : IsClosed A) (l : IsClosed B) (h : B ⊆ A)
    (v : A ⊆ range f.val) (a : (Subcomplex.quotientMapOfLE (supportedComplex_mono (R := R)
          (preimage_mono (compl_subset_compl.mpr h) : f.val ⁻¹' Aᶜ ⊆ f.val ⁻¹' Bᶜ))).QuasiIso) :
    (Subcomplex.quotientMapOfLE (supportedComplex_mono (R := R)
          (compl_subset_compl.mpr h))).QuasiIso := by
 let u : supportedComplex R Aᶜ ≤ supportedComplex R Bᶜ := supportedComplex_mono (compl_subset_compl.mpr h); let i : f.val ⁻¹' Aᶜ ⊆ f.val ⁻¹' Bᶜ := preimage_mono (compl_subset_compl.mpr h)
 intro j; have H : Bijective (((Subcomplex.quotientMapOfLE u).homologyMap j).comp ((chartMap f A).homologyMap j)) := by
    rw [← ChainMap.homologyMap_comm (chartMap_natural f h u i)]; exact (quasiIso_chartMap R f l (h.trans v) j).comp (a j)
 constructor
 · intro x y q; obtain ⟨x, rfl⟩ := (quasiIso_chartMap R f k v j).2 x; obtain ⟨y, rfl⟩ := (quasiIso_chartMap R f k v j).2 y; exact congrArg _ (H.1 q)
 intro x; obtain ⟨y, rfl⟩ := H.2 x; exact ⟨(chartMap f A).homologyMap j y, rfl⟩

def chartPointEquiv (f : EuclideanChart X (n+1)) (x) (j) :
    HomologyWithSupport R X {f.val x} j≃ₗ[R] Relative.Homology R (puncture (0 : ModelSpace (n+1)))
      j := by
 let U : Set X := {f.val x}; have w : U ⊆ range f.val := singleton_subset_iff.mpr (mem_range_self x)
 let H : HomologyWithSupport R X U j≃ₗ[R] Relative.Homology R (f.val ⁻¹' Uᶜ) j :=
   ((ChainMap.homologyEquiv (chartMap f U) (quasiIso_chartMap R f isClosed_singleton w) j).symm)
 have W : f.val ⁻¹' Uᶜ = {x}ᶜ := by ext; simp [U,f.prop.injective.eq_iff]
 let J : Relative.Homology R (f.val ⁻¹' Uᶜ) j≃ₗ[R] Relative.Homology R (puncture (0:ModelSpace (n+1))) j:=by rw [W]; exact pointEquiv R x j
 exact H.trans J

variable {K : Set (ModelSpace n)}

lemma quasiIso_of_convex [T2Space X] (h : IsCompact K) (p : Convex ℝ K) {x : ModelSpace n}
    (hx : x ∈ K) (w : (f.val '' K)ᶜ ⊆ ({f.val x}ᶜ : Set X)) :
    (Subcomplex.quotientMapOfLE (supportedComplex_mono (R := R) w)).QuasiIso := by
 apply quasiIso_of_chart R f ((h.image f.val.continuous).isClosed) isClosed_singleton
   (compl_subset_compl.mp w) (image_subset_range ..)
 have p0 : f.val ⁻¹' ((f.val '' K)ᶜ)= Kᶜ := by rw [preimage_compl,f.prop.injective.preimage_image]
 have p1 : f.val ⁻¹' ({f.val x}ᶜ)= {x}ᶜ := by ext; simp [f.prop.injective.eq_iff]
 generalize_proofs a; revert a; rw [p0, p1]; intro a; exact RadialExpansion.quasiIso_relative R h p hx

theorem subsingleton_off_dimension (v : HasCharts X (n+1)) (x : X) (j) (h : j ≠ n+1) :
    Subsingleton (HomologyWithSupport R X {x} j) := by
 obtain ⟨f, p, rfl⟩ := v x; have := DimensionShift.subsingleton_off_dimension R n j h; exact (chartPointEquiv R f p j).injective.subsingleton

end HomologyWithSupport

end

end OAI.Topology.LocalHomology

namespace OAI.Topology.LocalHomology.RelativeChains

open Set Function _root_.Topology Filter SingularHomology SingularHomology.Chains
  SingularHomology.Relative
noncomputable section
variable (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X] (U V : Set X) {n : ℕ}

abbrev away (n) := supportedIn R Uᶜ n

abbrev awayComplex := supportedComplex R Uᶜ

abbrev projection (n) : Chains R X n →ₗ[R] (awayComplex R U).quotientComplex.M n :=
  (awayComplex R U).projection.f n

lemma away_antitone {U V : Set X} (h : U ⊆ V) (n) : away R V n ≤ away R U n :=
  supportedComplex_mono (compl_subset_compl.mpr h) n

lemma away_union (n) : away R (U∪V) n = away R U n ⊓ away R V n := by
  rw [away, compl_union]; exact congrArg (fun p => Subcomplex.chains p n) supportedComplex_inter

def cycles (n) := ((awayComplex R U).quotientComplex.cycles n).comap (projection R U n)

def boundaries (n) := ((awayComplex R U).quotientComplex.boundaries n).comap (projection R U n)

lemma boundaries_le_cycles (n) : boundaries R U n ≤ cycles R U n :=
  Submodule.comap_mono ((awayComplex R U).quotientComplex.boundaries_le_cycles n)

variable {R}

lemma mem_boundaries {x : Chains R X n} :
    x ∈ boundaries R U n ↔ ∃ y, x-boundary R n y ∈ away R U n :=
  (awayComplex R U).projection_mem_boundaries

lemma away_mem_boundaries (U) {x : Chains R X n} (h : x ∈ away R U n) : x ∈ boundaries R U n :=
  (mem_boundaries U).2 ⟨0, by simp [h]⟩

def Fills (z : Chains R X n) (x : Chains R X (n+1)) : Prop := boundary R n x-z ∈ away R U n

lemma mem_cycles_iff_fills (x) : x ∈ cycles R U (n+1) ↔ Fills U (0 : Chains R X n) x := by
  rw [Fills, sub_zero]; exact (awayComplex R U).projection_mem_cycles

lemma sub_mem_cycles {z : Chains R X n} {x y} (t : Fills U z x) (v : Fills U z y) :
    x-y ∈ cycles R U (n+1) := by
 rw [mem_cycles_iff_fills, Fills, map_sub, sub_zero]; exact Eq.mp (by unfold Fills at t v; congr 1; abel) (Submodule.sub_mem _ t v)

lemma fills_of_homologous {z : Chains R X n} {x y} (t : x-y ∈ cycles R U (n+1)) (v : Fills U z y) :
    Fills U z x := by
 rw [mem_cycles_iff_fills, Fills, map_sub, sub_zero] at t; unfold Fills at v ⊢; exact Eq.mp (by congr 1; abel) (Submodule.add_mem _ t v)

lemma fills_mono {K L : Set X} {z : Chains R X n} {x} (u : L ⊆ K) (t : Fills K z x) : Fills L z x :=
  away_antitone R u n t

lemma boundaries_antitone {U V : Set X} (u : U ⊆ V) : boundaries R V n ≤ boundaries R U n := by
 intro x h; obtain ⟨y, v⟩ := (mem_boundaries V).1 h; exact (mem_boundaries U).2 ⟨y, away_antitone R u n v⟩

lemma cycles_antitone {U V : Set X} (u : U ⊆ V) : cycles R V (n+1) ≤ cycles R U (n+1) :=
  fun x h => (mem_cycles_iff_fills U x).2 (fills_mono u ((mem_cycles_iff_fills V x).1 h))

open SingularHomology.Excision

theorem glue_fillings (p : IsClosed U) (q : IsClosed V) {z : Chains R X n} {x y : Chains R X (n+1)}
    (bx : Fills U z x) (cy : Fills V z y) (e : x-y ∈ boundaries R (U∩V) (n+1)) :
   ∃ t : Chains R X (n+1), Fills (U∪V) z t ∧ t-x ∈ boundaries R U (n+1) ∧ t-y ∈
     boundaries R V (n+1) := by
 obtain ⟨w, t⟩ := (mem_boundaries _).1 e; rw [away, compl_inter] at t
 obtain ⟨r, _, h⟩ :=
   Excision.exists_small_representative p.isOpen_compl q.isOpen_compl _ t
     (show (smallComplex R Uᶜ Vᶜ).projection.f _ _ ∈ (smallComplex R Uᶜ Vᶜ).quotientComplex.cycles
       (n+1) from (smallComplex R Uᶜ Vᶜ).projection_mem_cycles.mpr (by
   change boundary R n _ ∈ smallChains R Uᶜ Vᶜ n; rw [map_sub, map_sub, show boundary R n (boundary R _ w) = 0 from (singularComplex R X).d_sq n w, sub_zero, smallChains_eq_sup]; refine Submodule.mem_sup.mpr ⟨_, bx, -(boundary R n y-z), Submodule.neg_mem _ cy, ?_⟩; abel))
 rw [smallChains_eq_sup] at h; obtain ⟨u, i, v, j, h⟩ := Submodule.mem_sup.mp h
 let l := x-u; have a : l-x ∈ boundaries R U (n+1) := away_mem_boundaries U (show l-x ∈ away R U (n+1) by dsimp [l]; rw [show x-u-x = -u by abel]; exact Submodule.neg_mem _ i)
 have b : l-y ∈ boundaries R V (n+1) := (mem_boundaries V).2 ⟨w+r, by rw [map_add]; refine (Eq.mp ?_ (show v ∈ away R V (n+1) from j)); dsimp [l]; congr 1; rw [show x-u-y-(boundary R (n+1) w+boundary R (n+1) r) = x-y-boundary R (n+1) w-boundary R (n+1) r-u by abel, ← h, add_sub_cancel_left]⟩
 exact ⟨l, show Fills _ _ _ by rw [Fills, away_union]; exact ⟨fills_of_homologous U (boundaries_le_cycles _ _ _ a) bx, fills_of_homologous V (boundaries_le_cycles _ _ _ b) cy⟩, a, b⟩

variable (R)

lemma subsingleton_iff (n) :
    Subsingleton (Relative.Homology R Uᶜ n) ↔ cycles R U n ≤ boundaries R U n := by
 rw [Relative.Homology, Complex.subsingleton_homology_iff]; constructor; exact fun k => Submodule.comap_mono k; intro k x h; obtain ⟨c, rfl⟩ := (awayComplex R U).shortExact.surjective n x; exact k h

variable {R}

theorem boundaries_inter_le (p : IsClosed U) (q : IsClosed V) (z : cycles R (U∩V) (n+1) ≤
      boundaries R (U∩V) (n+1)) :
    boundaries R U n ⊓ boundaries R V n ≤ boundaries R (U∪V) n := by
 intro x h; obtain ⟨y, u⟩ := (mem_boundaries U).1 h.1; obtain ⟨t, v⟩ := (mem_boundaries V).1 h.2; have a : Fills U x y := (away R _ n).neg_mem_iff.mp (by rw [neg_sub]; exact u); have b : Fills V x t := (away R _ n).neg_mem_iff.mp (by rw [neg_sub]; exact v)
 obtain ⟨l, p, _, _⟩ := glue_fillings U V p q a b (z (sub_mem_cycles _ (fills_mono inter_subset_left a) (fills_mono inter_subset_right b))); exact (mem_boundaries _).2 ⟨l, (away R (U∪V) n).neg_mem_iff.mp (by rw [neg_sub]; exact p)⟩

variable (p : X)

lemma boundary_of_point (K : Set X) (w : p ∈ K)
    (m : (Subcomplex.quotientMapOfLE (supportedComplex_mono (R := R)
          (compl_subset_compl.mpr (singleton_subset_iff.mpr w)))).QuasiIso) (x)
    (h : x ∈ cycles R K n) (t : x ∈ boundaries R {p} n) : x ∈ boundaries R K n := by
 apply (ChainMap.injective_iff _ _).1 (m n).1 _ h; exact t

end

end OAI.Topology.LocalHomology.RelativeChains

/-! ## Detection at points of a compact set -/

namespace OAI.Topology.LocalHomology

open Set Function _root_.Topology Filter TopologicalSpace Metric SingularHomology
  SingularHomology.Chains SingularHomology.Relative
open RelativeChains
noncomputable section
variable {R X : Type*} [CommRing R] [TopologicalSpace X] [T2Space X] {n j : ℕ} {U V : Set X}

lemma away_on_nhds (x : Chains R X n) (h : x ∈ away R U n) :
    ∃ V : Set X, IsOpen V ∧ U ⊆ V ∧ x ∈ away R V n :=
   ⟨(geometricSupport x)ᶜ, (isCompact_geometricSupport x).isClosed.isOpen_compl,
       fun _ u v => (mem_supportedIn x).1 h v u, (mem_supportedIn x).2 (by rw [compl_compl])⟩

lemma fills_on_nhds {x z} (h : Fills U (z : Chains R X n) x) :
    ∃ V : Set X, IsOpen V ∧ U ⊆ V ∧ Fills V z x :=
  away_on_nhds _ h

lemma cycle_on_nhds {x} (h : x ∈ cycles R U (n+1)) :
    ∃ V : Set X, IsOpen V ∧ U ⊆ V ∧ x ∈ cycles R V (n+1) := by
 simp_rw [mem_cycles_iff_fills] at *; exact fills_on_nhds h

lemma boundary_on_nhds {x} (h : x ∈ boundaries R U n) :
    ∃ V : Set X, IsOpen V ∧ U ⊆ V ∧ x ∈ boundaries R V n := by
 obtain ⟨y, t⟩ := (mem_boundaries _).1 h; obtain ⟨V, v, k, l⟩ := away_on_nhds _ t; exact ⟨V, v, k, (mem_boundaries _).2 ⟨y, l⟩⟩

structure CompactConvexIn (f : EuclideanChart X (n+1)) (K : Set X) : Prop where
  exists_preimage : ∃ A : Set (ModelSpace (n+1)), IsCompact A ∧ Convex ℝ A ∧ f.val '' A = K

variable {f : EuclideanChart X (n+1)} {K L : Set X}
namespace CompactConvexIn

omit [T2Space X] in
lemma isCompact (h : CompactConvexIn f K) : IsCompact K := by
  obtain ⟨A, a, _, rfl⟩ := h.exists_preimage; exact a.image (map_continuous _)

omit [T2Space X] in
lemma subset_range (h : CompactConvexIn f K) : K ⊆ range f.val := by
  obtain ⟨A, _, _, rfl⟩ := h.exists_preimage; exact image_subset_range ..

omit [T2Space X] in
lemma inter (h : CompactConvexIn f K) (b : CompactConvexIn f L) : CompactConvexIn f (K∩L) := by
 obtain ⟨A, a, e, rfl⟩ := h.exists_preimage; obtain ⟨B, z, k, rfl⟩ := b.exists_preimage; exact ⟨A∩B, a.inter z, e.inter k, image_inter f.prop.injective⟩

omit [T2Space X] in
lemma exists_nhds_subset (x : X) (k : x ∈ range f.val) (h : U∈𝓝 x) :
    ∃ Q : Set X, CompactConvexIn f Q ∧ Q∈𝓝 x ∧ Q ⊆ U := by
 obtain ⟨x, rfl⟩ := k; obtain ⟨ε, a, v⟩ := nhds_basis_closedBall.mem_iff.1 (f.val.continuous.continuousAt.preimage_mem_nhds h); exact ⟨f.val '' (closedBall x ε), ⟨closedBall x ε, isCompact_closedBall .., convex_closedBall .., rfl⟩, f.prop.isOpenMap.image_mem_nhds (closedBall_mem_nhds _ a), image_subset_iff.mpr v⟩

end CompactConvexIn

namespace HomologyWithSupport
variable (R)
/-- In and above the top degree, vanishing on a compact set is detected at its points. -/
def DetectedAtPoints (n) (K : Set X) :=
  ∀ j : ℕ, n ≤ j → ∀ x ∈ cycles R K (j+1), (∀ p ∈ K, x ∈ boundaries R {p} (j+1)) → x ∈
    boundaries R K (j+1)

private lemma exact_above_dimension (v : HasCharts X (n+1)) (k : DetectedAtPoints R n K)
    (t : n < j) :
    cycles R K (j+1) ≤ boundaries R K (j+1) := by
 intro x h; exact k j t.le x h fun p w => (RelativeChains.subsingleton_iff ..).1 (subsingleton_off_dimension R v p (j+1) (by omega)) (cycles_antitone (singleton_subset_iff.mpr w) h)

theorem detected_union (v : HasCharts X (n+1)) (c : IsClosed K) (l : IsClosed L)
    (p : DetectedAtPoints R n K) (q : DetectedAtPoints R n L) (r : DetectedAtPoints R n (K∩L)) :
    DetectedAtPoints R n (K∪L) := by
 intro j w x h t; apply RelativeChains.boundaries_inter_le K L c l (exact_above_dimension R v r (by omega)); exact ⟨p j w x (cycles_antitone subset_union_left h) (fun a b => t a (Or.inl b)), q j w x (cycles_antitone subset_union_right h) (fun a b => t a (Or.inr b))⟩

omit [T2Space X] in
lemma boundary_empty (x : Chains R X n) : x ∈ boundaries R ∅ n :=
  away_mem_boundaries _ (by rw [away, compl_empty]; exact mem_supportedIn_univ x)

lemma detected_empty (X : Type*) [TopologicalSpace X] (n) : DetectedAtPoints R n (∅ : Set X) :=
  fun _ _ x _ _ => boundary_empty R x

lemma detected_convex (p : CompactConvexIn f K) : DetectedAtPoints R n K := by
 rcases K.eq_empty_or_nonempty with t|⟨x,k⟩; rw [t]; exact detected_empty R X n
 intro j _ y z q; obtain ⟨A, a, h, rfl⟩ := p.exists_preimage; rcases k with ⟨x, k, rfl⟩; have l : f.val x ∈ f.val '' A := mem_image_of_mem _ k
 exact boundary_of_point (f.val x) _ l (quasiIso_of_convex R f a h k
     (compl_subset_compl.mpr (singleton_subset_iff.mpr l))) y z (q _ l)

lemma detected_convex_union {ι : Type*} (v : HasCharts X (n+1)) (s : Finset ι) (F : ι → Set X)
    (t : ∀ i, CompactConvexIn f (F i)) :
    DetectedAtPoints R n (⋃ i ∈ s, F i) := by
 classical
 induction s using Finset.induction generalizing F with
 | empty=> simpa using detected_empty R X n
 | insert i s h ih=>
   rw [Finset.set_biUnion_insert]; apply detected_union R v (t i).isCompact.isClosed (s.isCompact_biUnion (fun i _ => (t i).isCompact)).isClosed (detected_convex R (t i)) (ih F t); simpa [inter_iUnion] using ih (fun j => F i∩ F j) (fun j => (t i).inter (t j))

private lemma detected_in_chart (k : HasCharts X (n+1)) (f : EuclideanChart X (n+1))
    (c : IsCompact K) (l : K ⊆ range f.val) :
    DetectedAtPoints R n K := by
 intro j h x t v; obtain ⟨Q, q0, Qb, Qz⟩ := cycle_on_nhds t
 have w (p : K) :
     ∃ U : Set X, CompactConvexIn f U ∧ U ∈ 𝓝 p.val ∧ U ⊆ Q ∧ x ∈ boundaries R U (j+1) := by
   obtain ⟨Y, b, l', m⟩ := boundary_on_nhds (v _ p.prop); obtain ⟨U, t, p', i⟩ := CompactConvexIn.exists_nhds_subset _ (l p.prop) (inter_mem (b.mem_nhds (l' (mem_singleton _))) (q0.mem_nhds (Qb p.prop))); exact ⟨U, t, p', i.trans inter_subset_right, boundaries_antitone (i.trans inter_subset_left) m⟩
 choose F a b d m using w; obtain ⟨s, h⟩ := c.elim_finite_subcover (fun i : K => interior (F i)) (fun _ => isOpen_interior) (fun p h => mem_iUnion.mpr ⟨⟨p, h⟩, mem_interior_iff_mem_nhds.mpr (b ⟨p, h⟩)⟩); let Z := ⋃ i ∈ s, F i; refine boundaries_antitone (show K ⊆ Z from h.trans ?_) ((detected_convex_union R k s F a) j ?_ x (cycles_antitone (show Z ⊆ Q from iUnion₂_subset fun i _ => d i) Qz) ?_)
 · exact iUnion₂_mono fun i _ => interior_subset
 · assumption
 intro p v; rcases mem_iUnion₂.mp v with ⟨i, a, u⟩; exact boundaries_antitone (singleton_subset_iff.mpr u) (m i)

private lemma detected_chart_union {ι : Type*} (k : HasCharts X (n+1)) (s : Finset ι)
    (F : ι → Set X) (t : ∀ i, IsCompact (F i) ∧ ∃ f : EuclideanChart X (n+1), F i ⊆ range f.val) :
    DetectedAtPoints R n (⋃ i ∈ s, F i) := by
 classical
 induction s using Finset.induction with
 | empty=> simpa using detected_empty R X n
 | insert i s h ih=> obtain ⟨a,f,l⟩:= t i; rw [Finset.set_biUnion_insert]; have w : IsCompact (⋃ i∈s,F i):= s.isCompact_biUnion fun i _=>(t i).1; exact detected_union R k a.isClosed w.isClosed (detected_in_chart R k f a l) ih (detected_in_chart R k f (a.inter w) (inter_subset_left.trans l))

theorem detected_compact (k : HasCharts X (n+1)) (c : IsCompact K) : DetectedAtPoints R n K := by
 have v (p : K) : ∃ U : Set X, U ∈ 𝓝 p.val ∧ ∃ f : EuclideanChart X (n+1), CompactConvexIn f U := by
   obtain ⟨f, h⟩ := k p; obtain ⟨Y, t, a, _⟩ := CompactConvexIn.exists_nhds_subset _ h univ_mem; exact ⟨Y, a, f, t⟩
 choose F a f t using v; obtain ⟨s, h⟩ := c.elim_finite_subcover (fun i => interior (F i)) (fun _ => isOpen_interior) (fun p h => mem_iUnion.mpr ⟨⟨p, h⟩, mem_interior_iff_mem_nhds.mpr (a ⟨p, h⟩)⟩)
 rw [show K = ⋃ i ∈ s, K∩ F i from by simp_rw [← inter_iUnion]; apply Eq.symm; exact inter_eq_self_of_subset_left (h.trans (iUnion₂_mono (fun i _ => interior_subset)))]
 exact detected_chart_union R k s (fun i => K∩ F i) (fun i => ⟨c.inter (t i).isCompact, f i,
       inter_subset_right.trans (t i).subset_range⟩)

end HomologyWithSupport
end

end OAI.Topology.LocalHomology

/-! ## Relative filling classes -/

namespace OAI.Topology.LocalHomology

open Set Function _root_.Topology Filter TopologicalSpace Metric SingularHomology
  SingularHomology.Chains SingularHomology.Relative
open RelativeChains
noncomputable section
variable {R X : Type*} [CommRing R] [TopologicalSpace X] {K L U : Set X} {x : X} {n : ℕ}

def FillingClass (z : Chains R X n) (K : Set X) :=
  {l : Chains R X (n+1) ⧸ boundaries R K (n+1) // ∃ c, Fills K z c ∧ (boundaries R K _).mkQ c = l}

namespace FillingClass
variable (z : Chains R X n)

instance (K) : TopologicalSpace (FillingClass z K) := ⊥

instance (K) : DiscreteTopology (FillingClass z K) := ⟨rfl⟩

def ofChain (K) (y : Chains R X (n+1)) (h : Fills K z y) : FillingClass z K :=
  ⟨(boundaries R K _).mkQ y, y, h, rfl⟩

lemma exists_representative (c : FillingClass z K) : ∃ x h, ofChain z K x h = c := by
  obtain ⟨x, h, e⟩ := c.property; exact ⟨x, h, Subtype.ext e⟩

lemma ofChain_eq_iff (x y : Chains R X (n+1)) (h : Fills K z x) (t : Fills K z y) :
    ofChain z K x h = ofChain z K y t ↔ x-y ∈ boundaries R K (n+1) :=
  Subtype.ext_iff.trans (Submodule.Quotient.eq _)

def restrict (p : L ⊆ K) (x : FillingClass z K) : FillingClass z L :=
     ⟨Submodule.mapQ _ (boundaries R L _) LinearMap.id (fun _ t => boundaries_antitone p t) x.val, by obtain ⟨x, h, rfl⟩ := exists_representative z x; exact ⟨x, fills_mono p h, rfl⟩⟩

lemma restrict_ofChain (p : L ⊆ K) (x h) :
    restrict z p (ofChain z K x h) = ofChain z L x (fills_mono p h) := rfl

lemma restrict_restrict (a : U ⊆ L) (b : L ⊆ K) (x) :
    restrict z a (restrict z b x) = restrict z (a.trans b) x := by
  obtain ⟨x, h, rfl⟩ := exists_representative z x; rw [restrict_ofChain, restrict_ofChain, restrict_ofChain]

abbrev germ (p : x ∈ K) := restrict z (singleton_subset_iff.mpr p)

private lemma exists_filling (l : z ∈ cycles R K n) (w : Subsingleton (Relative.Homology R Kᶜ n)) :
    ∃ x, Fills K z x := by
 obtain ⟨y, t⟩ := (mem_boundaries _).1 ((RelativeChains.subsingleton_iff ..).1 w l); exact ⟨y, (away R K n).neg_mem_iff.mp (by rwa [neg_sub])⟩

private lemma lift_relative_cycle (p : L ⊆ K)
    (u : Surjective ((Subcomplex.quotientMapOfLE (supportedComplex_mono (R := R)
          (compl_subset_compl.mpr p))).homologyMap (n+1)))
    (x : Chains R X (n+1)) (e : x ∈ cycles R L (n+1)) : ∃ y ∈ cycles R K (n+1), y-x ∈
      boundaries R L (n+1) := by
 let l := awayComplex R L; obtain ⟨b, a, t⟩ := (ChainMap.surjective_iff _ _).1 u (projection R L (n+1) x) e; obtain ⟨y, rfl⟩ := (awayComplex R K).shortExact.surjective _ b; refine ⟨y, a, ?_⟩; change projection R L (n+1) _ ∈ l.quotientComplex.boundaries (n+1); erw [map_sub]; exact t

lemma bijective_germ_of_convex [T2Space X] (e : z ∈ cycles R K n) {f : EuclideanChart X (n+1)}
    (A : CompactConvexIn f K) {x : X} (p : x ∈ K) :
    Bijective (germ z p) := by
 obtain ⟨P, t, h, rfl⟩ := A.exists_preimage; rcases p with ⟨x, i, rfl⟩; have b : {(f.val x)} ⊆ f.val '' P := singleton_subset_iff.mpr (mem_image_of_mem _ i); have w := HomologyWithSupport.quasiIso_of_convex R f t h i (compl_subset_compl.mpr b); constructor
 · intro a z' v; obtain ⟨y, k, rfl⟩ := exists_representative z a; obtain ⟨y', k', rfl⟩ := exists_representative z z'; unfold germ at v; rw [restrict_ofChain, restrict_ofChain] at v; exact (ofChain_eq_iff ..).2 (RelativeChains.boundary_of_point (f.val x) _ (mem_image_of_mem _ i) w (y-y') (sub_mem_cycles _ k k') ((ofChain_eq_iff z y y' (fills_mono b k) (fills_mono b k')).1 v))
 intro a; obtain ⟨y,c,rfl⟩:= exists_representative z a; have : Subsingleton (Relative.Homology R ({f.val x}ᶜ:Set X) n):= by have:= DimensionShift.subsingleton_off_dimension R n n (by omega); exact (HomologyWithSupport.chartPointEquiv R f x n).injective.subsingleton
 obtain ⟨d, e⟩ := exists_filling z e (w n).1.subsingleton; obtain ⟨p, h', l⟩ := lift_relative_cycle b (w _).2 (y-d) (sub_mem_cycles _ c (fills_mono b e)); have t : Fills (f.val '' P) z (p+d) := fills_of_homologous _ (show p+d-d ∈ cycles R _ _ by rwa [add_sub_cancel_right]) e; refine ⟨ofChain _ _ _ t, ?_⟩; unfold germ; rw [restrict_ofChain, ofChain_eq_iff, show p+d-y = p-(y-d) by abel]; exact l

lemma eq_of_germs {x y : FillingClass z K} [T2Space X] (k : HasCharts X (n+1)) (v : IsCompact K)
    (e : ∀ p, ∀ h : p ∈ K, germ z h x = germ z h y) :
    x = y := by
 obtain ⟨x, h, rfl⟩ := exists_representative z x; obtain ⟨y, t, rfl⟩ := exists_representative z y; apply (ofChain_eq_iff ..).2; refine HomologyWithSupport.detected_compact R k v n le_rfl _ (sub_mem_cycles _ h t) ?_; intro p a; exact (ofChain_eq_iff z x y (fills_mono (singleton_subset_iff.mpr a) h) (fills_mono (singleton_subset_iff.mpr a) t)).1 (e p a)

lemma glue (p : IsClosed K) (q : IsClosed L) (x : FillingClass z K) (y : FillingClass z L)
    (e : restrict z (show K∩L ⊆ K from inter_subset_left) x = restrict z inter_subset_right y) :
      ∃ a : FillingClass z (K∪L), restrict z subset_union_left a = x ∧
      restrict z subset_union_right a = y := by
 obtain ⟨x, h, rfl⟩ := exists_representative z x; obtain ⟨y, t, rfl⟩ := exists_representative z y; rw [restrict_ofChain, restrict_ofChain, ofChain_eq_iff] at e; obtain ⟨b, v, w, k⟩ := glue_fillings K L p q h t e; refine ⟨ofChain z _ _ v, ?_, ?_⟩ <;> rw [restrict_ofChain, ofChain_eq_iff] <;> assumption

end FillingClass
end

end OAI.Topology.LocalHomology

/-! ## The space of germs of local fillings -/

namespace OAI.Topology.LocalHomology

open Set Function _root_.Topology Filter TopologicalSpace Metric SingularHomology
  SingularHomology.Chains SingularHomology.Relative
open RelativeChains
noncomputable section
variable {R X : Type*} [CommRing R] [TopologicalSpace X] {n : ℕ}
variable (z : Chains R X n)

structure FillingSpace where
  basepoint : X
  value : FillingClass z {basepoint}

namespace FillingSpace
variable {U V K : Set X}

def atPoint (K) (x : X) (h : x ∈ K) (c : FillingClass z K) : FillingSpace z :=
  ⟨x, FillingClass.germ z h c⟩

def localSection {K} (c : FillingClass z K) (x : interior K) : FillingSpace z :=
  atPoint z K x (interior_subset x.prop) c

instance : TopologicalSpace (FillingSpace z) where
 IsOpen U := ∀ K (c : FillingClass z K), IsOpen (localSection z c ⁻¹' U)
 isOpen_univ := by simp
 isOpen_inter _ _ h t := fun K c=> by rw [preimage_inter]; exact (h K c).inter (t K c)
 isOpen_sUnion u h := fun K c=> by simp only [preimage_sUnion]; exact isOpen_iUnion (fun i=> isOpen_iUnion (fun t => h i t K c))

lemma isOpen_iff (U : Set (FillingSpace z)) :
    IsOpen U ↔ ∀ K (c : FillingClass z K), IsOpen (localSection z c ⁻¹' U) := Iff.rfl

lemma continuous_basepoint : Continuous (basepoint (z := z)) :=
  continuous_def.mpr (fun _ v => (isOpen_iff z _).2 (fun K _ => v.preimage
        (continuous_subtype_val (p := fun x => x ∈ interior K))))

lemma continuous_localSection (c : FillingClass z K) : Continuous (localSection z c) :=
  continuous_def.mpr fun _ h => h K c

lemma mk_eq_iff {x : X} {u v : FillingClass z {x}} :
    (⟨x, u⟩ : FillingSpace z) = ⟨x, v⟩ ↔ u = v := by
  simp

lemma injective_localSection (c : FillingClass z K) : Injective (localSection z c) :=
  fun _ _ p => Subtype.ext (congrArg basepoint p)

variable [T2Space X]

lemma isOpenMap_localSection (c : FillingClass z K) : IsOpenMap (localSection z c) := by
 intro U u; obtain ⟨x, v, rfl⟩ := FillingClass.exists_representative z c; apply (isOpen_iff ..).2; intro F d; obtain ⟨y, k, rfl⟩ := FillingClass.exists_representative z d; refine isOpen_iff_mem_nhds.mpr ?_; rintro ⟨q, l⟩ ⟨⟨t, w⟩, b, h⟩
 obtain rfl : t = q := congrArg basepoint h; have a : x-y ∈ boundaries R {t} (n+1) := (FillingClass.ofChain_eq_iff z x y (fills_mono (singleton_subset_iff.mpr (interior_subset w)) v) (fills_mono (singleton_subset_iff.mpr (interior_subset l)) k)).1 (show _ from (mk_eq_iff z).1 h); obtain ⟨P, p, T, a⟩ := boundary_on_nhds a
 let L : Set X := (fun x : ↥(interior K) => (x : X)) '' U; have g : IsOpen L := isOpen_interior.isOpenMap_subtype_val U u
 have gf : L∩P ∈ 𝓝 t := (g.inter p).mem_nhds ⟨mem_image_of_mem _ b, T (mem_singleton _)⟩; refine mem_of_superset ((continuous_subtype_val (p := fun x => x ∈ interior F)).continuousAt.preimage_mem_nhds gf) ?_; rintro ⟨s, m⟩ ⟨⟨⟨s', m'⟩, b, r⟩, hh⟩; dsimp at r; subst s'; refine ⟨⟨s, m'⟩, b, (mk_eq_iff z).2 ?_⟩; change FillingClass.germ z _ _ = FillingClass.germ z _ _; rw [FillingClass.germ, FillingClass.germ, FillingClass.restrict_ofChain, FillingClass.restrict_ofChain, FillingClass.ofChain_eq_iff]; exact boundaries_antitone (singleton_subset_iff.mpr hh) a

lemma isOpenEmbedding_localSection (c : FillingClass z K) : IsOpenEmbedding (localSection z c) :=
  .of_continuous_injective_isOpenMap (continuous_localSection z c) (injective_localSection z c)
    (isOpenMap_localSection z c)

variable (h : z ∈ (singularComplex R X).cycles n) (f : EuclideanChart X (n+1))
  (t : CompactConvexIn f K)

private def trivializationInv (p : (interior K) × FillingClass z K) := localSection z p.2 p.1
include t h
private lemma isOpenEmbedding_trivializationInv :
    IsOpenEmbedding (trivializationInv z (K := K)) := by
 apply IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_prod_of_discrete_right.mpr (fun c => continuous_localSection z c)) _ (isOpenMap_prod_of_discrete_right.mpr (fun c => isOpenMap_localSection z c)); rintro ⟨x, u⟩ ⟨y, v⟩ p; obtain rfl : x = y := Subtype.ext (congrArg basepoint p); have a : u = v := (FillingClass.bijective_germ_of_convex z ((awayComplex R K).projection.maps_cycles h) t (interior_subset x.prop)).1 ((mk_eq_iff z).1 p); rw [a]

private lemma range_trivializationInv :
    range (trivializationInv z (K := K)) = basepoint ⁻¹' interior K := by
 ext x; constructor; rintro ⟨⟨x, a⟩, rfl⟩; exact x.prop
 cases x with
 | mk x u=> intro p; change x∈ interior K at p; obtain ⟨c,e⟩:= (FillingClass.bijective_germ_of_convex z ((awayComplex R K).projection.maps_cycles h) t (interior_subset p)).2 u; exact ⟨(⟨x,p⟩,c),(mk_eq_iff z).2 e⟩

lemma evenlyCovered {y} (w : y ∈ interior K) :
    IsEvenlyCovered (basepoint (z := z)) y (FillingClass z K) := by
 let H := ((isOpenEmbedding_trivializationInv z h f t).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr (range_trivializationInv z h f t)); refine ⟨inferInstance, interior K, w, isOpen_interior, isOpen_interior.preimage (continuous_basepoint z), H.symm, ?_⟩; intro q; obtain ⟨⟨a, c⟩, rfl⟩ := H.surjective q; rw [Homeomorph.symm_apply_apply]; rfl
omit t
include h in
lemma isCoveringMap (k : HasCharts X (n+1)) : IsCoveringMap (basepoint (z := z)) := by
 intro x; obtain ⟨f, t⟩ := k x; obtain ⟨U, u, p, _⟩ := CompactConvexIn.exists_nhds_subset _ t univ_mem; exact (evenlyCovered z h f u (mem_interior_iff_mem_nhds.mpr p)).to_isEvenlyCovered_preimage

end FillingSpace
end

end OAI.Topology.LocalHomology

/-! ## Global sections of the covering -/

namespace OAI.Topology.LocalHomology

open Set Function _root_.Topology Filter TopologicalSpace Metric SingularHomology
  SingularHomology.Chains SingularHomology.Relative
open RelativeChains FillingSpace
noncomputable section
variable {R X : Type*} [CommRing R] [TopologicalSpace X] [T2Space X] {n : ℕ}
variable (z : Chains R X n) (H : HasCharts X (n+1)) {K L : Set X}
namespace FillingClass
variable {z}

def Represents (F : C(X, FillingSpace z)) {K} (a : FillingClass z K) : Prop :=
  ∀ x (h : x ∈ K), atPoint z K x h a = F x

variable (F : C(X, FillingSpace z))

omit [T2Space X] in
lemma represents_restrict {a : FillingClass z K} (e : L ⊆ K) (h : Represents F a) :
    Represents F (restrict z e a) :=
  fun x
    k => by rw [← h x (e k)]; apply (FillingSpace.mk_eq_iff z).2; exact restrict_restrict z _ e _

def RepresentableOn (K) := ∃ a : FillingClass z K, Represents F a

include H in
lemma representableOn_union (a : IsCompact K) (b : IsCompact L) (p : RepresentableOn F K)
    (q : RepresentableOn F L) :
    RepresentableOn F (K∪L) := by
 obtain ⟨c, u⟩ := p; obtain ⟨d, v⟩ := q; let l : K∩L ⊆ K := inter_subset_left; let r : K∩L ⊆ L := inter_subset_right
 obtain ⟨w, t, h⟩ :=
   glue _ a.isClosed b.isClosed c d (eq_of_germs z H (a.inter b) (fun x p => (mk_eq_iff z).1
         (((represents_restrict F l u) x p).trans (((represents_restrict F r v) x p).symm))))
 refine ⟨w,fun x p=>?_⟩; rcases p with i|j
 · rw [← u x i, ← t]; exact (mk_eq_iff z).2 (restrict_restrict z (singleton_subset_iff.mpr i) subset_union_left w).symm
 rw [← v x j, ← h]; exact (mk_eq_iff z).2 (restrict_restrict z (singleton_subset_iff.mpr j) subset_union_right w).symm

include H in
lemma representableOn_finsetUnion {ι : Type*} (S : ι → Set X) (k : Finset ι)
    (a : ∀ i, IsCompact (S i)) (b : ∀ i, RepresentableOn F (S i)) :
    RepresentableOn F (⋃ i ∈ k, S i) := by
 classical
 induction k using Finset.induction with
 | empty=> simp; exact ⟨ofChain z ∅ 0 (by rw [Fills,away,compl_empty]; exact mem_supportedIn_univ _), fun _ h=>False.elim h⟩
 | insert i r h ih => rw [Finset.set_biUnion_insert]; exact representableOn_union H _ (a i) (r.isCompact_biUnion fun j _=>a j) (b i) ih

omit [T2Space X] in
private lemma exists_fiber (e : ∀ x, (F x).basepoint = x) (x) :
    ∃ y : FillingClass z {x}, ⟨x, y⟩ = F x := by
 specialize e x; generalize w : F x = p at *; cases p; dsimp at e; subst x; exact ⟨_, rfl⟩

include H in
lemma representableOn_nhds (u : z ∈ (singularComplex R X).cycles n) (e : ∀ x, (F x).basepoint = x)
    (x : X) :
    ∃ V : Set X, V∈𝓝 x ∧ IsCompact V ∧ RepresentableOn F V := by
 obtain ⟨f, h⟩ := H x; obtain ⟨V, v, k, _⟩ := CompactConvexIn.exists_nhds_subset _ h univ_mem; obtain ⟨y, a⟩ := exists_fiber F e x; let j : x ∈ interior V := mem_interior_iff_mem_nhds.mpr k; obtain ⟨z', b⟩ := (bijective_germ_of_convex z ((awayComplex R V).projection.maps_cycles u) v (interior_subset j)).2 y
 have hU : F ⁻¹' range (localSection z z')∈𝓝 x :=
   ((isOpenEmbedding_localSection z z').isOpen_range.preimage F.continuous).mem_nhds
     (show F x ∈ range (localSection z z') from ⟨⟨x, j⟩, (show localSection z z' ⟨x, j⟩ =
           ⟨x, y⟩ from (FillingSpace.mk_eq_iff z).2 b).trans a⟩)
 obtain ⟨W, s, p, w⟩ := CompactConvexIn.exists_nhds_subset _ h (inter_mem k hU); have H0 : W ⊆ V := w.trans inter_subset_left
 refine ⟨W, p, s.isCompact, restrict z H0 z', fun a i => ?_⟩; obtain ⟨⟨b, u'⟩, d⟩ := (w i).2; obtain rfl : b = a := (show b = (F a).basepoint from congrArg FillingSpace.basepoint d).trans (e a); rw [← d]; exact (mk_eq_iff z).2 (restrict_restrict z (singleton_subset_iff.mpr i) H0 z')

include H in
theorem representableOn_compact (u : z ∈ (singularComplex R X).cycles n)
    (e : ∀ x, (F x).basepoint = x) (k : IsCompact K) :
    RepresentableOn F K := by
 choose B a b c using representableOn_nhds H F u e; obtain ⟨s, h⟩ := k.elim_finite_subcover (fun i => interior (B i)) (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (a x)⟩); have p : K ⊆ ⋃ i ∈ s, B i := h.trans (iUnion₂_mono fun i _ => interior_subset); obtain ⟨t, v⟩ := representableOn_finsetUnion H F B s b c; exact ⟨_, represents_restrict F p v⟩

def globalSection (z : Chains R X n) (e : FillingClass z univ) : C(X, FillingSpace z) :=
  ContinuousMap.comp ⟨localSection z e, continuous_localSection z e⟩
    ⟨fun x => ⟨x, by simp⟩, by fun_prop⟩

omit [T2Space X] in
lemma globalSection_apply (e : FillingClass z univ) (x) :
    globalSection z e x = atPoint z _ x (mem_univ _) e := rfl

variable [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

include H in
theorem bijective_global_germ (u : z ∈ (singularComplex R X).cycles n) (x : X) :
    Bijective (germ z (mem_univ x)) := by
 have L (v : FillingClass z {x}) :=
   (isCoveringMap z u H).existsUnique_continuousMap_lifts (ContinuousMap.id X) x ⟨x, v⟩ rfl
 constructor
 · intro c d h; have w : globalSection z c = globalSection z d := (L (germ z _ c)).unique ⟨globalSection_apply .., rfl⟩ ⟨(mk_eq_iff z).2 h.symm, rfl⟩; exact eq_of_germs z H isCompact_univ fun y _ => (mk_eq_iff z).1 (show FillingSpace.atPoint z _ y _ _ = FillingSpace.atPoint z _ y _ _ from DFunLike.congr_fun w y)
 intro v; obtain ⟨F, ⟨w, a⟩⟩ := (L v).exists; obtain ⟨c, t⟩ := representableOn_compact H F u (congrFun a) isCompact_univ; exact ⟨c, (mk_eq_iff z).1 ((t x (mem_univ _)).trans w)⟩

end FillingClass
end

end OAI.Topology.LocalHomology

/-! ## Top homology and orientation -/

namespace OAI.Topology.LocalHomology

open Set Function _root_.Topology Filter Metric SingularHomology SingularHomology.Chains
  SingularHomology.Relative
open RelativeChains FillingSpace
noncomputable section
variable {R X : Type*} [CommRing R] [TopologicalSpace X] [T2Space X] {n : ℕ}
variable (R) [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
variable (H : HasCharts X (n+1))
namespace Orientation

omit [T2Space X] [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
lemma away_univ (n : ℕ) : away R (univ : Set X) n=⊥ := by
 unfold away; rw [compl_univ]; change supported R _=⊥; rw [show simplicesIn (∅:Set X) n=∅ from eq_empty_of_forall_notMem (fun _ w => w (vertex 0)), supported, Finsupp.supported_empty]

omit [T2Space X] [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
lemma mem_boundaries_univ (x : Chains R X n) :
    x ∈ boundaries R Set.univ n ↔ x ∈ LinearMap.range (boundary R n) := by
 rw [mem_boundaries]; constructor; rintro ⟨y, v⟩; rw [away_univ, Submodule.mem_bot, sub_eq_zero] at v; exact ⟨y, v.symm⟩; rintro ⟨y, rfl⟩; exact ⟨y, by simp⟩

omit [T2Space X] [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
private lemma fills_zero_univ {x : Chains R X (n+1)} :
    Fills univ 0 x ↔ x ∈ (singularComplex R X).cycles (n+1) := by
  rw [Fills, away_univ, Submodule.mem_bot, sub_zero]; exact ((singularComplex R X).mem_cycles_succ ..).symm

abbrev toLocalHomology (x : X) :
    SingularHomology.Homology R X (n+1) →ₗ[R] HomologyWithSupport R X {x} (n+1) :=
  (awayComplex R {x}).projection.homologyMap _

include H in
lemma bijective_toLocalHomology (x : X) : Bijective (toLocalHomology R (n := n) x) := by
 let z := (0 : Chains R X n); have v := FillingClass.bijective_global_germ (z := z) H (Submodule.zero_mem _) x; constructor
 · apply (ChainMap.injective_iff _ _).2; intro c h k; change Chains R X (n+1) at c; have w : c-(0:Chains R X (n+1))∈ boundaries R {x} (n+1):= by rw [sub_zero]; exact k
   have hc := (fills_zero_univ R).2 h; have hv := (fills_zero_univ R).2 (Submodule.zero_mem ((singularComplex R X).cycles (n+1))); have hw : FillingClass.ofChain z univ c hc = FillingClass.ofChain z univ 0 hv := v.1 (by erw [FillingClass.germ, FillingClass.restrict_ofChain, FillingClass.restrict_ofChain, FillingClass.ofChain_eq_iff]; exact w)
   erw [FillingClass.ofChain_eq_iff, sub_zero] at hw; exact (mem_boundaries_univ R c).1 hw

 · apply (ChainMap.surjective_iff _ _).2; intro c h; obtain ⟨y, rfl⟩ := (awayComplex R {x}).shortExact.surjective _ c; obtain ⟨c, e⟩ := v.2 (FillingClass.ofChain z _ y ((mem_cycles_iff_fills _ _).1 h)); obtain ⟨t, a, rfl⟩ := FillingClass.exists_representative z c; have d := (FillingClass.ofChain_eq_iff z t y (RelativeChains.fills_mono (subset_univ _) a) ((mem_cycles_iff_fills _ _).1 h)).1 e; refine ⟨t, (fills_zero_univ R).1 a, ?_⟩; change projection R {x} (n+1) t-projection R {x} _ y ∈ _; erw [← map_sub]; exact d

end Orientation
end

end OAI.Topology.LocalHomology
