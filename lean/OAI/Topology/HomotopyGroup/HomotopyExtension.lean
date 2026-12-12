import OAI.Topology.HomotopyGroup.FillingRelation
import OAI.Topology.SingularHomology.Excision

/-!
Radial expansion gives a retraction onto the base and sides of a cylinder. Applied to a simplex,
this extends homotopies from its boundary.
-/

/-! ## Elementary simplex topology -/

namespace OAI.Topology.HomotopyGroup

open SingularHomology SingularHomology.Chains Function Set Filter _root_.Topology TopologicalSpace
  Metric
open SingularHomology.SimplexCone
open scoped unitInterval
noncomputable section
variable {n m : ℕ}

namespace SimplexBoundary

def boundary (n : ℕ) : Set (Simplex n) := {x| ∃ i, x i=0}

def faceUnion (U : Set (Fin (n+1))) := {x:Simplex n | ∃ i∈U, x i=0}

@[simp] lemma faceUnion_univ : faceUnion (univ : Set (Fin (n+1))) = SimplexBoundary.boundary n := by
  ext; simp [faceUnion, SimplexBoundary.boundary]

lemma mem_range_facet (x : Simplex (n+1)) (i : Fin (n+2)) : x ∈ range (facet i) ↔ x i = 0 := by
 constructor; rintro ⟨y,rfl⟩; exact SimplexCone.facet_apply_self i y; intro u; have v:= Analysis.FunctionSimplex.stdSimplex.sum_eq_one x; rw [Fin.sum_univ_succAbove _ i, u,zero_add] at v; let y:Simplex n:=⟨fun j=> x (i.succAbove j),fun _=> Analysis.FunctionSimplex.stdSimplex.zero_le x _,v⟩; refine ⟨y, DFunLike.ext _ _ ?_⟩; intro q; rcases Fin.eq_self_or_eq_succAbove i q with t|⟨j,rfl⟩; subst q; exact (SimplexCone.facet_apply_self ..).trans u.symm; exact SimplexCone.facet_apply_succAbove i y j

lemma facet_mem_boundary (i : Fin (n+2)) (x : Simplex n) :
    facet i x ∈ SimplexBoundary.boundary (n+1) :=
  ⟨i, SimplexCone.facet_apply_self i x⟩

lemma facet_mem_faceUnion (i : Fin (n+2)) {U : Set (Fin (n+2))} (t : i ∈ U) (x : Simplex n) :
    facet i x ∈ faceUnion U :=
  ⟨i, t, SimplexCone.facet_apply_self i x⟩

lemma isClosedEmbedding_facet (i : Fin (n+2)) : IsClosedEmbedding (facet i) :=
  ((facet i).continuous.isClosedEmbedding (fun x _y t => DFunLike.ext _ _
        (fun j => ((SimplexCone.facet_apply_succAbove i x j).symm.trans
          ((DFunLike.congr_fun t (i.succAbove j)).trans (SimplexCone.facet_apply_succAbove ..))))))

lemma mem_boundary_of_overlap {i j : Fin (n+2)} {x y : Simplex n} (h : i ≠ j)
    (t : facet i x = facet j y) :
    x ∈ SimplexBoundary.boundary n := by
 rcases Fin.eq_self_or_eq_succAbove i j with r|⟨s,rfl⟩; exact (h r.symm).elim; exact ⟨s,(SimplexCone.facet_apply_succAbove i x s).symm.trans ((DFunLike.congr_fun t _).trans (SimplexCone.facet_apply_self ..))⟩

lemma exists_common_face {i j : Fin (n+2)} (h : i ≤ j) {x y : Simplex (n+1)}
    (w : facet i.castSucc x = facet j.succ y) :
    ∃ z, facet j z = x ∧ facet i z = y := by
 have t : x j = 0 := (SimplexCone.facet_apply_succAbove i.castSucc x j).symm.trans ((DFunLike.congr_fun w _).trans (by rw [Fin.succAbove_of_le_castSucc _ _ (show i.castSucc ≤ j.castSucc from h)]; exact SimplexCone.facet_apply_self ..)); obtain ⟨Z, rfl⟩ := (mem_range_facet x j).2 t; exact ⟨Z, rfl, (isClosedEmbedding_facet j.succ).injective ((DFunLike.congr_fun (facet_facet h) Z).symm.trans w)⟩

variable {X : Type*} [TopologicalSpace X]

lemma agree_of_face_identities {V : Set (Fin (n+3))} {f : ∀ _i : Fin (n+3), C(Simplex (n+1), X)}
    (H : ∀ i j : Fin (n+2), i ≤ j→i.castSucc ∈ V→ j.succ ∈ V→ (f i.castSucc).comp (facet j) =
      (f j.succ).comp (facet i)) (i j : Fin (n+3)) (x : Simplex (n+1)) (k : i ∈ V) (v : j ∈ V)
    (y : Simplex (n+1)) (t : facet i x = facet j y) :
    f i x = f j y := by
 have a (i j : Fin (n+3)) (x : Simplex (n+1)) (k : i ∈ V) (v : j ∈ V) (y : Simplex (n+1))
     (t : facet i x = facet j y) (p : i < j) :
     f i x = f j y := by
    obtain ⟨i,rfl⟩:=Fin.eq_castSucc_of_ne_last (x:=i) (fun t=> not_lt.mpr (Fin.le_last j) (t ▸ p)); obtain ⟨j,rfl⟩:= Fin.eq_succ_of_ne_zero (i:=j) (fun t=> not_lt.mpr (Fin.zero_le i.castSucc) (t ▸ p)); have e:i≤j:= by change i.val<j.val+1 at p; omega
    obtain ⟨z, rfl, rfl⟩ := exists_common_face e t; exact DFunLike.congr_fun (H _ _ e k v) z
 rcases lt_trichotomy i j with w|w|w; exact a i j x k v y t w; subst i; rw [(isClosedEmbedding_facet j).injective t]; exact (a j i y v k x t.symm w).symm

end SimplexBoundary

namespace FaceGluing
open SimplexBoundary

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
variable (U : Set (Fin (n+2)))

private def intoUnion (x : Fin (n+2)) (t : x ∈ U) : C(Simplex n, ↥(SimplexBoundary.faceUnion U)) :=
  ⟨fun p => ⟨facet x p, facet_mem_faceUnion x t p⟩, by fun_prop⟩

private def glueMap : C(Y × (U × Simplex n), Y × faceUnion U) := by
 let g (x : U × Simplex n) := intoUnion U x.1.val x.1.prop x.2; have k : Continuous g := continuous_prod_of_discrete_left.mpr fun a => (intoUnion U a.val a.prop).continuous; exact ⟨fun t => (t.1, g t.2), continuous_fst.prodMk (k.comp continuous_snd)⟩

private lemma isQuotientMap_glueMap : IsQuotientMap (glueMap (Y := Y) U) := by
 apply IsQuotientMap.of_surjective_continuous _ (map_continuous _); rintro ⟨x, t, h⟩; obtain ⟨i, h, v⟩ := h; obtain ⟨p, rfl⟩ := (mem_range_facet t i).2 v; exact ⟨(x, ⟨i, h⟩, p), rfl⟩

omit [CompactSpace Y] [T2Space Y] in
private lemma glueMap_mk (p : Simplex n) (z : Y) (i) (t : i ∈ U) :
    glueMap U (z, ⟨i, t⟩, p) = (z, (⟨facet i p, facet_mem_faceUnion i t p⟩ : faceUnion U)) := rfl

omit [CompactSpace Y] [T2Space Y] in
private lemma glueMap_apply (x : Y×(U × Simplex n)) :
    glueMap U x = (x.1, (⟨facet x.2.1.val x.2.2, facet_mem_faceUnion _ x.2.1.prop x.2.2⟩ :
          faceUnion U)) := rfl

private def onFaces (f : Fin (n+2) → C(Y× Simplex n, X)) : C(Y × (U × Simplex n), X) := by
 let F (x : Y×(U × Simplex n)) := f x.2.1.val (x.1, x.2.2)
 exact ⟨F, (show Continuous (fun x : U × (Y×Simplex n) => f x.1.val
         x.2) from continuous_prod_of_discrete_left.mpr (fun i => map_continuous (f i.val))).comp
     (f := fun x : Y × (U× Simplex n) => (x.2.1, x.1, x.2.2)) (continuous_snd.fst.prodMk
       (continuous_fst.prodMk continuous_snd.snd))⟩

omit [CompactSpace Y] [T2Space Y] in
private lemma onFaces_apply (f : Fin (n+2) → C(Y× Simplex n, X)) (x) :
    onFaces U f x = f x.2.1.val (x.1, x.2.2) := rfl

omit [CompactSpace Y] [T2Space Y] in
private lemma factorsThrough_glueMap (f : Fin (n+2) → C(Y× Simplex n, X))
    (h : ∀ i ∈ U, ∀ j ∈ U, ∀ z : Y, ∀ p q : Simplex n, facet i p = facet j q→ f i (z, p) =
      f j (z, q)) :
    FactorsThrough (onFaces U f) (glueMap (Y := Y) U) := by
 intro x y w; rw [glueMap_apply, glueMap_apply] at w; have k := congrArg (fun x : Y × faceUnion U => x.1) w; have m := congrArg (fun x : Y × faceUnion U => x.2.val) w; rw [onFaces_apply, onFaces_apply, show x.1 = y.1 from k]; exact h x.2.1.val x.2.1.prop y.2.1.val y.2.1.prop y.1 x.2.2 y.2.2 m

private theorem exists_lift (G : C(Y × (U × Simplex n), X)) (k : FactorsThrough G (glueMap U)) :
    ∃ H : C(Y× faceUnion U, X), H.comp (glueMap U) = G :=
  ⟨(isQuotientMap_glueMap (Y := Y) U).lift G k, (isQuotientMap_glueMap (Y := Y) U).lift_comp G k⟩

theorem glue_family (f : Fin (n+2) → C(Y× Simplex n, X))
    (h : ∀ i ∈ U, ∀ j ∈ U, ∀ z : Y, ∀ p q : Simplex n, facet i p = facet j q→ f i (z, p) =
        f j (z, q)) : ∃ g : C(Y × faceUnion U, X), ∀ z : Y, ∀ i, ∀ h : i ∈ U, ∀ p,
      g (z, ⟨facet i p, facet_mem_faceUnion i h p⟩) = f i (z, p) := by

 obtain ⟨H, z⟩ := exists_lift U (onFaces U f) (factorsThrough_glueMap U f h); refine ⟨H, fun y i e p => ?_⟩; let x : Y × (U × Simplex n) := (y, ⟨i, e⟩, p); rw [← glueMap_mk U]; exact ((show H (glueMap U x) = onFaces U f x from DFunLike.congr_fun z x).trans (onFaces_apply U f x))

lemma glue_faces (f : Fin (n+2) → C(Simplex n, X)) (h : ∀ i ∈ U, ∀ j ∈ U, ∀ p q : Simplex n,
      facet i p = facet j q→f i p = f j q) :
    ∃ g : C(↥(faceUnion U), X), ∀ i, ∀ h : i ∈ U, ∀ p, g ⟨facet i p, facet_mem_faceUnion i h p⟩ =
      f i p := by
 obtain ⟨g, t⟩ := glue_family U (fun i => (f i).comp (.snd : C(Unit× Simplex n, Simplex n))) (fun i v j u _ => h i v j u); exact ⟨g.comp (ContinuousMap.prodMk (.const _ ()) (.id _)), fun i e => t () i e⟩

end FaceGluing
end

end OAI.Topology.HomotopyGroup

namespace OAI.Topology.HomotopyGroup

open SingularHomology SingularHomology.Chains Function Set Filter _root_.Topology TopologicalSpace
  Metric
open scoped unitInterval
noncomputable section
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {U V : Set X}

lemma glue_closed (p : IsClosed U) (q : IsClosed V) (h : U∪ V = univ) (f : C(U, Y)) (g : C(V, Y))
    (w : ∀ x (a : x ∈ U) (b : x ∈ V), f ⟨x, a⟩ = g ⟨x, b⟩) :
    ∃ l : C(X, Y), (∀ x : U, l x.val = f x) ∧ ∀ x : V, l x.val = g x := by
 classical
 have r {x : X} (h0 : x ∉ U) : x ∈ V := (show x ∈ U∪ V from h ▸ mem_univ _).resolve_left h0; let l (x : X) := if p : x ∈ U then f ⟨x, p⟩ else g ⟨x, r p⟩; have a (x : U) : l x.val = f x := dite_eq_left x.prop
 have k (x:V): l x.val=g x:= by unfold l; split_ifs with p; exact w _ p x.prop; rfl
 have C : ContinuousOn l U := continuousOn_iff_continuous_domRestrict.mpr (by rw [show U.domRestrict l = f from funext a]; exact map_continuous _)
 have D : ContinuousOn l V := continuousOn_iff_continuous_domRestrict.mpr (by rw [show V.domRestrict l = g from funext k]; exact map_continuous _)
 exact ⟨⟨l, continuousOn_univ.mp (h ▸ C.union_of_isClosed D p q)⟩, a, k⟩

abbrev expansionDomain (f : X→ℝ) : Set (X×ℝ) := {x|1≤ x.2∧ x.2*f x.1≤1}

def unitExpansion {f : X→ℝ} (x : X) (p : f x ≤ 1) : expansionDomain f :=
  ⟨(x, 1), le_rfl, by change 1*f x ≤ 1; rwa [one_mul]⟩

structure RadialPair (U : Set X) where
 gauge : C(X, ℝ)
 gauge_le_one (x : X) : gauge x ≤ 1
 gauge_nonneg (x : X) : 0 ≤ gauge x
 eq_level_set : U={x | gauge x=1}
 expand : C(expansionDomain (gauge), X)
 expand_one (x : X) : expand (unitExpansion x (gauge_le_one x)) = x
 gauge_expand (x : expansionDomain gauge) : gauge (expand x) = x.val.2 * gauge x.val.1

namespace RadialPair
variable {V : Set Y} (p : RadialPair U) (q : RadialPair V)

lemma mem_iff (x : X) : x ∈ U ↔ p.gauge x = 1 := Set.ext_iff.mp p.eq_level_set x

def productPair : RadialPair (U ×ˢ (univ : Set Y) ∪ univ ×ˢ V) := by
 let g(x : X×Y) := max (p.gauge x.1) (q.gauge x.2); let e : C(X×Y, ℝ) := ⟨g, Continuous.max (p.gauge.continuous.comp continuous_fst) (q.gauge.continuous.comp continuous_snd)⟩; have top (x : X×Y) : e x ≤ 1 := max_le (p.gauge_le_one _) (q.gauge_le_one _)
 let f (x : expansionDomain e) : expansionDomain p.gauge := ⟨(x.val.1.1, x.val.2), x.prop.1, le_trans (mul_le_mul_of_nonneg_left (le_max_left (p.gauge x.val.1.1) (q.gauge x.val.1.2)) (zero_le_one.trans x.prop.1)) x.prop.2⟩; let h (x : expansionDomain e) : expansionDomain q.gauge := ⟨(x.val.1.2, x.val.2), x.prop.1, le_trans (mul_le_mul_of_nonneg_left (le_max_right (p.gauge x.val.1.1) (q.gauge x.val.1.2)) (zero_le_one.trans x.prop.1)) x.prop.2⟩
 refine ⟨e, top, fun x => (p.gauge_nonneg x.1).trans (le_max_left _ _), ?_,
     ⟨fun x => (p.expand (f x), q.expand (h x)), ?_⟩, fun x => Prod.ext (p.expand_one x.1)
     (q.expand_one x.2), ?_⟩
 · ext x; change _ ↔ max (p.gauge _) (q.gauge _)=1; constructor; rintro (h|h); rw [show p.gauge x.1=1 from (mem_iff p _).1 h.1,max_eq_left (q.gauge_le_one _)]; rw [show q.gauge x.2=1 from (mem_iff q _).1 h.2,max_eq_right (p.gauge_le_one _)]; intro k; rcases le_total (p.gauge x.1) (q.gauge x.2) with v|v; rw [max_eq_right v] at k; exact Or.inr ⟨mem_univ _, (mem_iff q _).2 k⟩; rw [max_eq_left v] at k; exact Or.inl ⟨(mem_iff p _).2 k,mem_univ _⟩
 · unfold f h; fun_prop
 intro x; change max (p.gauge (p.expand (f x))) (q.gauge (q.expand (h x))) = _; rw [p.gauge_expand (f x), q.gauge_expand (h x)]; exact (mul_max_of_nonneg _ _ (zero_le_one.trans x.prop.1)).symm

def cylinderBase (U : Set X) := {x : I × X| x.1=0 ∨ x.2∈ U}

private def denominator (x : I × X) := max (2-(x.1 : ℝ)) (2*p.gauge x.2)

private def factor (x : I×X) := 2/(denominator p x)

private lemma denominator_pos (x : I×X) : 0 < denominator p x :=
  lt_of_lt_of_le (by linarith [x.1.prop.2] : (0 : ℝ) < 2-x.1.val) (le_max_left _ _)

private lemma denominator_le_two (x : I×X) : denominator p x ≤ 2 :=
  max_le (by linarith [x.1.prop.1]) (by linarith [p.gauge_le_one x.2])

private lemma factor_mul_denominator (x : I×X) : factor p x*denominator p x = 2 :=
  div_mul_cancel₀ _ (denominator_pos p x).ne'

private lemma one_le_factor (x : I×X) : 1 ≤ factor p x := by
  unfold factor; apply (le_div_iff₀ (denominator_pos p x)).mpr; simpa using denominator_le_two p x

private lemma factor_mul_gauge_le_one (x : I×X) : factor p x*p.gauge x.2 ≤ 1 := by
 have L := mul_le_mul_of_nonneg_left (le_max_right (2-x.1.val) (2*p.gauge x.2)) (zero_le_one.trans (one_le_factor p x)); change factor p x*(2*_ ) ≤ factor p x*denominator p x at L; rw [factor_mul_denominator] at L; linarith

private def expansionPoint (x : I× X) : expansionDomain p.gauge :=
  ⟨(x.2, factor p x), one_le_factor .., factor_mul_gauge_le_one ..⟩

private def time (x : I×X) : I := by
 refine ⟨2- factor p x*(2-(x.1 : ℝ)), ?_, ?_⟩; have L := (mul_le_mul_of_nonneg_left (le_max_left (2-x.1.val) (2*p.gauge x.2)) (zero_le_one.trans (one_le_factor p x))).trans_eq (factor_mul_denominator p x); linarith
 have k:= one_le_factor p x; have i : 1≤ (2:ℝ)-x.1:= by linarith [x.1.prop.2]
 nlinarith

def retract : C(I × X, cylinderBase U) := by
 let g (x : I× X) := (time p x, p.expand (expansionPoint p x)); have G (x : I× X) : g x ∈ cylinderBase U := by
   have k:= factor_mul_denominator p x; rcases le_total (2-x.1.val) (2*p.gauge x.2) with h|h; swap; unfold denominator at k; rw [max_eq_left h] at k; exact Or.inl (Subtype.ext (sub_eq_zero.mpr k.symm))
   unfold denominator at k; rw [max_eq_right h] at k; apply Or.inr; apply (mem_iff p _).2; change p.gauge (p.expand (expansionPoint p x)) = 1; rw [p.gauge_expand]; change factor p x*p.gauge x.2 = 1; linarith
 have h : Continuous (factor p) :=
   continuous_const.div (Continuous.max (by fun_prop) (by fun_prop))
     (fun _ => (denominator_pos p _).ne')
 exact ⟨fun x => ⟨g x, G x⟩, Continuous.subtype_mk (f := g) ((Continuous.subtype_mk (by fun_prop) ..).prodMk (p.expand.continuous.comp (f := expansionPoint p) (by unfold expansionPoint; fun_prop))) _⟩

theorem retract_fixed {x : I×X} (t : x ∈ cylinderBase U) : p.retract x = ⟨x, t⟩ := by
 have k : denominator p x = 2 := le_antisymm (denominator_le_two p x) (by
   obtain h|h:=t; have l : x.1.val=0:= congrArg (fun x:I=> x.val) h; simp [denominator,l]
   apply le_trans _ (le_max_right (2-x.1.val) (2*p.gauge x.2)); rw [show p.gauge x.2 = 1 from (mem_iff p _).1 h]; norm_num)
 have i : factor p x=1:= by rw [factor,k]; norm_num
 refine Subtype.ext (Prod.ext (Subtype.ext (show 2-factor p x*(2-x.1.val) = x.1.val from by rw [i]; ring)) ?_); change p.expand (expansionPoint p x) = x.2; rw [show expansionPoint p x = unitExpansion x.2 (p.gauge_le_one _) from Subtype.ext (Prod.ext rfl i), p.expand_one]

end RadialPair
end

end OAI.Topology.HomotopyGroup

/-! ## Radial expansion from the barycenter -/

namespace OAI.Topology.HomotopyGroup

open SingularHomology SingularHomology.Chains Function Set Filter _root_.Topology TopologicalSpace
  Metric
open scoped unitInterval
noncomputable section
variable {n : ℕ}
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {U : Set X} {V : Set Y}
namespace RadialPair
namespace Simplex
local notation "N" => Fin (n+1)
local notation "F" => ((n:ℝ)+1)
def minCoord (x : SingularHomology.Simplex n) :=
  Finset.univ.inf' Finset.univ_nonempty fun i : N => x i

lemma minCoord_le (x : SingularHomology.Simplex n) (i) : minCoord x ≤ x i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma minCoord_nonneg (x : SingularHomology.Simplex n) : 0 ≤ minCoord x :=
  Finset.le_inf' _ _ (fun i _ => Analysis.FunctionSimplex.stdSimplex.zero_le x i)

lemma continuous_minCoord (_x : SingularHomology.Simplex n) : Continuous (minCoord (n := n)) :=
  Continuous.finset_inf'_apply _ (fun i _ => (continuous_apply i).comp continuous_subtype_val)

private def gauge (n) : C(SingularHomology.Simplex n, ℝ) where
 toFun x := 1-(n+1 : ℝ)*minCoord x
 continuous_toFun := continuous_const.sub (Continuous.mul continuous_const (continuous_minCoord (vertex 0 : SingularHomology.Simplex n)))

private lemma gauge_nonneg (x : SingularHomology.Simplex n) : 0 ≤ gauge n x := by
 have q : ∑ i : N, minCoord x ≤ ∑ i : N, x i := Finset.sum_le_sum fun i _ => minCoord_le x i; rw [Analysis.FunctionSimplex.stdSimplex.sum_eq_one] at q; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at q; exact sub_nonneg.mpr q

private lemma gauge_le_one (x : SingularHomology.Simplex n) : gauge n x ≤ 1 := by
 have k:=minCoord_nonneg x; change 1-F * minCoord x ≤ _; have i:0≤F:= by positivity
 nlinarith
local notation "c" => (F⁻¹)
private def expandedCoord (x : expansionDomain (gauge n)) (i : Fin (n+1)) : ℝ :=
  c+x.val.2*(x.val.1 i-c)

private lemma dim_succ_pos : 0 < F := by positivity

private lemma dim_succ_mul_center : F*c = 1 := mul_inv_cancel₀ dim_succ_pos.ne'

private lemma expandedCoord_nonneg (x : expansionDomain (gauge n)) (i) : 0 ≤ expandedCoord x i := by
 have a := x.prop; obtain ⟨a, t⟩ := a; replace t : x.val.2*(1-F*minCoord x.val.1) ≤ 1 := t; unfold expandedCoord; apply le_of_mul_le_mul_left (a := F) _ dim_succ_pos; rw [mul_add, dim_succ_mul_center, mul_left_comm F, mul_sub, dim_succ_mul_center, mul_zero];
 set L := (x.val.1 i); have h : x.val.2* (F*minCoord x.val.1 - 1) ≤ x.val.2*(F*L-1) := mul_le_mul_of_nonneg_left (by gcongr; exact minCoord_le ..) (zero_le_one.trans a)
 linarith

private def expand (n) : C(expansionDomain (gauge n), SingularHomology.Simplex n) := by
 refine ⟨fun x => ⟨expandedCoord x, expandedCoord_nonneg x, ?_⟩, Continuous.subtype_mk ?_ _⟩; unfold expandedCoord; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Analysis.FunctionSimplex.stdSimplex.sum_eq_one]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, dim_succ_mul_center, sub_self, mul_zero, add_zero]
 apply continuous_pi; intro i; exact continuous_const.add ((continuous_snd.comp continuous_subtype_val).mul ((((continuous_apply i).comp continuous_subtype_val).comp (continuous_fst.comp continuous_subtype_val)).sub continuous_const))

lemma mem_boundary_iff {t : SingularHomology.Simplex n} :
    t ∈ SimplexBoundary.boundary n ↔ minCoord t = 0 := by
 constructor; rintro ⟨i, v⟩; exact le_antisymm ((minCoord_le t i).trans_eq v) (minCoord_nonneg t); intro k; obtain ⟨i, -, v⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => t i; exact ⟨i, v.symm.trans k⟩

private lemma minCoord_expand (x : expansionDomain (gauge n)) :
    minCoord (expand n x) = c+x.val.2*(minCoord x.val.1 - c) := by
 obtain ⟨i, -, t⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => x.val.1 i; apply le_antisymm; exact (minCoord_le (expand n x) i).trans_eq (by rw [show minCoord x.val.1 = x.val.1 i from t]; rfl)
 apply Finset.le_inf'; intro i _; change _ ≤ c+ _; apply add_le_add; exact le_rfl; exact mul_le_mul_of_nonneg_left (sub_le_sub_right (minCoord_le x.val.1 i) _) (zero_le_one.trans x.prop.1)

variable (n) in
def boundaryPair  : RadialPair (SimplexBoundary.boundary n) := by
 refine ⟨gauge n, gauge_le_one, gauge_nonneg, ?_, expand n, ?_, ?_⟩; ext x; rw [mem_boundary_iff]; change _ ↔ 1-F*minCoord x = 1; exact ⟨fun y => by rw [y, mul_zero, sub_zero], fun h => (mul_eq_zero.mp (sub_eq_self.mp h)).resolve_left dim_succ_pos.ne'⟩
 · intro x; apply DFunLike.ext; intro i; change c+ 1*(x i-c) = x i; ring
 intro x; change 1-F*minCoord (expand n x) = _*(1-F*minCoord x.val.1); rw [minCoord_expand x, mul_add, dim_succ_mul_center (n := n), mul_left_comm F, mul_sub, dim_succ_mul_center]; ring

end Simplex

protected def pull (H : X ≃ₜ Y) (p : RadialPair V) (h : U = H ⁻¹' V) : RadialPair U := by
 let f : C(X, ℝ) := p.gauge.comp ⟨H, H.continuous⟩; let k : C(expansionDomain f, expansionDomain p.gauge) := ⟨fun x => ⟨(H x.val.1, x.val.2), x.prop⟩, by fun_prop⟩
 refine ⟨f, fun x => p.gauge_le_one (H x), fun x => p.gauge_nonneg (H x), Set.ext (fun x => ?_ ),
     (show C(Y, X) from ⟨H.symm, H.symm.continuous⟩).comp (p.expand.comp k), ?_ , ?_⟩
 · rw [h]; exact p.mem_iff (H x)
 · intro x; change H.symm (p.expand (unitExpansion (H x) (p.gauge_le_one _))) = x; rw [p.expand_one, H.symm_apply_apply]
 intro x; change p.gauge (H (H.symm (p.expand (k x)))) = _; rw [H.apply_symm_apply]; exact p.gauge_expand _

abbrev endpoints : Set (↥I) := {0, 1}

def intervalPair : RadialPair endpoints :=
  RadialPair.pull Endpoints.intervalHomeomorph.symm (Simplex.boundaryPair 1) (by
 ext x; obtain ⟨x,rfl⟩:= Endpoints.intervalHomeomorph.surjective x; simp only [mem_insert_iff,mem_singleton_iff,Set.mem_preimage, Homeomorph.symm_apply_apply]; rw [show (0:↥I)=Endpoints.intervalHomeomorph (vertex 0) from rfl,show (1:↥I)=Endpoints.intervalHomeomorph (vertex 1) from rfl]; simp only [EmbeddingLike.apply_eq_iff_eq]; constructor; rintro (rfl|rfl); exact ⟨1,rfl⟩; exact ⟨0,rfl⟩
 rintro ⟨i, v⟩; obtain ⟨y, q⟩ := (SimplexBoundary.mem_range_facet x i).2 v; have : Subsingleton (SingularHomology.Simplex 0) := inferInstanceAs (Subsingleton ↥(Analysis.FunctionSimplex.stdSimplex ℝ (Fin 1))); rw [← q, Subsingleton.elim y (vertex 0), facet_vertex]; fin_cases i; exact Or.inr rfl; exact Or.inl rfl)

lemma isClosed (p : RadialPair U) : IsClosed U :=
  p.eq_level_set ▸ isClosed_eq p.gauge.continuous continuous_const

lemma extend_homotopy (p : RadialPair U) (f : C(X, Y)) (g : C(I × U, Y))
    (t : ∀ x : U, f x.val = g (0, x)) :
    ∃ H : C(I × X, Y), (∀ x : X, H (0, x) = f x) ∧ ∀ x : I× U, H (x.1, x.2.val) = g x := by
 let L:Set (cylinderBase U) := {x| x.val.1=0}; let Z:Set (cylinderBase U):= {x| x.val.2∈ U}; let y (x:L):= f x.val.val.2; let k (x:Z) := g (x.val.val.1,(⟨x.val.val.2,x.prop⟩:U)); let w (x : Z):= x.val.val; have C : IsClosed (cylinderBase U):= by unfold cylinderBase; exact (isClosed_eq continuous_fst continuous_const).union ((p.isClosed).preimage continuous_snd)
 obtain ⟨H, Y, W⟩ := glue_closed (U := L) (V := Z) (isClosed_eq (by fun_prop) continuous_const) ((p.isClosed).preimage (continuous_snd.comp continuous_subtype_val)) (eq_univ_of_forall (fun x => x.prop)) (ContinuousMap.mk y (by unfold y; fun_prop)) ⟨k, by unfold k; fun_prop⟩ (by intro x a b; exact (t (⟨x.val.2, b⟩ : U)).trans (congrArg g (Prod.ext a.symm rfl)))
 refine ⟨H.comp p.retract, ?_ , ?_⟩; intro x; rw [ContinuousMap.comp_apply, p.retract_fixed (x := (0, x)) (Or.inl rfl)]; exact Y (⟨⟨(0, x), Or.inl rfl⟩, rfl⟩ : L)
 intro x; rw [ContinuousMap.comp_apply, p.retract_fixed (x := (x.1, x.2.val)) (Or.inr x.2.prop)]; exact W (⟨⟨(x.1, x.2.val), Or.inr x.2.prop⟩, x.2.prop⟩ : Z)

end RadialPair
end

end OAI.Topology.HomotopyGroup
