import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.TietzeExtension
import OAI.Topology.HomotopyGroup.Hurewicz

/-!
Maps into locally Euclidean spaces extend near compact sets. Compatible simplex homotopies descend
to unions of faces.
-/

/-! ## Extension near a compact set -/

namespace OAI.Topology.HomologySphere

open Set Function Filter _root_.Topology TopologicalSpace Metric
open HomotopyGroup HomotopyGroup.Hurewicz SingularHomology SingularHomology.Chains
open scoped unitInterval
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def LocallyEuclidean (X : Type) [TopologicalSpace X] :=
  ∀ x : X, ∃ d : ℕ, ∃ e : OpenPartialHomeomorph X (Fin d→ℝ), x ∈ e.source

variable {K U V : Set Y}
namespace LocallyEuclidean

private def ExtendsNear (f : Y → X) (T U : Set Y) : Prop :=
  ∃ V : Set Y, U ⊆ V ∧ IsOpen V ∧ ∃ g : Y → X, ContinuousOn g V ∧ EqOn f g (V∩T)

omit [TopologicalSpace Y] in
private lemma glue_functions {Z} [TopologicalSpace Z] (f g : Y→Z) (h : EqOn f g (U∩V)) :
    ∃ F : Y→ Z, EqOn f F U ∧ EqOn g F V := by
 classical
 refine ⟨fun y => if y ∈ U then f y else g y, fun y h => ?_, fun y v => ?_⟩; exact (ite_eq_left h).symm; by_cases p : y ∈ U; exact (ite_eq_left p |>.trans (h (x := y) ⟨p, v⟩)).symm; exact (ite_eq_right p).symm

section
variable [NormalSpace Y] (k : IsClosed K) (f : Y → X) (p : ContinuousOn f K)
include k p
private lemma extendsNear_union {d} (e : OpenPartialHomeomorph X (Fin d→ ℝ)) (h : U ⊆ K)
    (H : IsClosed U) (v : ∀ x ∈ U, f x ∈ e.source) (o : IsClosed V) (r : ExtendsNear f K V) :
    ExtendsNear f K (U∪V) := by
 obtain ⟨B, b, O, g, q, r⟩ := r; obtain ⟨A, i, E, G⟩ := normal_exists_closure_subset o O b; let C := closure A; have k' : ContinuousOn g C := q.mono G
 let D : Set Y := (K ∩ f ⁻¹' e.sourceᶜ) ∪ (C∩ g ⁻¹' e.sourceᶜ); have L : IsClosed D := (p.preimage_isClosed_of_isClosed k e.open_source.isClosed_compl).union (k'.preimage_isClosed_of_isClosed isClosed_closure e.open_source.isClosed_compl)
 have s : U⊆ Dᶜ := by intro x p' r'; rcases r' with v'|v'; exact v'.2 (v x p'); exact v'.2 ((r ⟨G v'.1,h p'⟩) ▸ v x p')
 obtain ⟨T, t, F, W⟩ := normal_exists_closure_subset H L.isOpen_compl s
 let y := closure T; have a₀(x : Y)(h : x ∈ y∩K) : f x ∈ e.source := not_not.mp (fun v => W h.1 (.inl ⟨h.2, v⟩)); have a₁(x : Y)(h : x ∈ y∩C) : g x ∈ e.source := not_not.mp (fun v => W h.1 (.inr ⟨h.2, v⟩)); let R := (y∩K)∪(y∩C)
 obtain ⟨Y0, Y1, Y2⟩ := glue_functions (U := y∩K) (V := y∩C) (e ∘ f) (e ∘ g) (fun x p => congrArg e (r ⟨G p.2.2, p.1.2⟩));
 have C0 : ContinuousOn Y0 R :=
   ((e.continuousOn.comp (p.mono inter_subset_right) a₀).congr Y1.symm).union_of_isClosed
     ((e.continuousOn.comp (k'.mono inter_subset_right) a₁).congr Y2.symm)
     (isClosed_closure.inter k) (isClosed_closure.inter isClosed_closure)
 obtain ⟨F', T'⟩ :=
   ContinuousMap.exists_restrict_eq (show IsClosed R from (isClosed_closure.inter k).union
       (isClosed_closure.inter isClosed_closure)) (show C(R, Fin d→ℝ) from ⟨R.domRestrict Y0,
         C0.domRestrict⟩)
 let Z := T ∩ F' ⁻¹' e.target; let f' := e.symm ∘ F'; have eq {x} (v : x ∈ R) : F' x = Y0 x := DFunLike.congr_fun T' (⟨x, v⟩ : R); have neat {x} (v : x ∈ y∩K) : F' x = e (f x) := (eq (Or.inl v)).trans (Y1 v).symm; have fast {x} (v : x ∈ y∩ C) : F' x = e (g x) := (eq (Or.inr v)).trans (Y2 v).symm;
 have w1 : U⊆Z:= fun x h'=> ⟨F h', (show F' x∈e.target from (neat ⟨subset_closure (F h'), h h'⟩) ▸ (e.map_source (v x h')))⟩; have t0 {x} (v : x∈ y∩K) : f' x=f x:= by change e.symm (F' x)=_; rw [neat v, e.left_inv (a₀ x v)]
 have t1 (x) (v : x∈ y∩C) : f' x=g x:= by change e.symm (F' x)=_; rw [fast v,e.left_inv (a₁ x v)]
 let z:IsOpen Z:= t.inter (e.open_target.preimage F'.continuous); obtain ⟨r',l',w⟩:= glue_functions (U:=Z) (V:=A) f' g (fun x v=> t1 x ⟨subset_closure v.1.1,subset_closure v.2⟩); refine ⟨Z∪A,union_subset_union w1 E,z.union i,r', ((e.symm.continuousOn.comp F'.continuous.continuousOn inter_subset_right).congr l'.symm).union_of_isOpen ((q.mono (subset_closure.trans G)).congr w.symm) z i,?_⟩; intro x u; rcases u.1 with b|b; exact (t0 ⟨subset_closure b.1,u.2⟩).symm.trans (l' b); exact (r ⟨G (subset_closure b),u.2⟩).trans (w b)

end

theorem extendsNear_compact [NormalSpace Y] [T2Space Y] (t : LocallyEuclidean X) (k : IsCompact K)
    (f : Y → X) (p : ContinuousOn f K) :
    ∃ U : Set Y, K ⊆ U ∧ IsOpen U ∧ ∃ g : Y → X, ContinuousOn g U ∧ EqOn g f K := by
 have s (x : K) :
     ∃ V : Set Y, IsOpen V ∧ x.val ∈ V ∧ ∃ d, ∃ e : OpenPartialHomeomorph X (Fin d→ℝ),
       MapsTo f (K∩closure V) e.source := by
   obtain ⟨d, e, h⟩ := t (f x.val); let H0 := p.preimage_isClosed_of_isClosed k.isClosed e.open_source.isClosed_compl; obtain ⟨U, v, M, H⟩ := normal_exists_closure_subset isClosed_singleton H0.isOpen_compl (singleton_subset_iff.mpr (show x.val ∉ K ∩ f ⁻¹' e.sourceᶜ from fun t => t.2 h)); exact ⟨U, v, M (mem_singleton _), d, e, fun y b => not_not.mp (fun u => H b.2 ⟨b.1, u⟩)⟩
 choose U v u d e a using s; let W(i : K) := K∩closure (U i); have w (i : K) : IsClosed (W i) := k.isClosed.inter isClosed_closure;
 obtain ⟨T, h⟩ := k.elim_finite_subcover U v (fun x h => mem_iUnion.mpr ⟨⟨x, h⟩, u ⟨x, h⟩⟩)
 have L (r : Finset K) : ExtendsNear f K (⋃ i ∈ r, W i) := by
   classical
   induction r using Finset.induction with | empty=> exact ⟨∅,by simp,isOpen_empty,f,continuousOn_empty _, fun _ _=>rfl⟩ | insert i o h ih=> rw [Finset.set_biUnion_insert]; exact extendsNear_union k.isClosed f p (e i) inter_subset_left (w i) (fun i=> (@a _ i)) (o.finite_toSet.isClosed_biUnion (fun i _=>w i)) ih
 have t:K ⊆ ⋃ i∈T,W i:= fun x t=> by obtain ⟨i,p,v⟩:= mem_iUnion₂.mp (h t); exact mem_iUnion₂.mpr ⟨i,p,t,subset_closure v⟩
 obtain ⟨U, i, h, V, T', l⟩ := L T; exact ⟨U, t.trans i, h, V, T', (fun x p => (l (show x ∈ U∩ K from ⟨i (t p), p⟩)).symm)⟩

variable {A : Set Y} (q : C(A, X))

private def extendFun [Nonempty X] (y : Y) := by
  classical exact if p : y ∈ A then q ⟨y, p⟩ else Classical.arbitrary X

private lemma extendFun_apply [Nonempty X] (x : A) : extendFun q x.val = q x := dite_eq_left _

lemma exists_continuous_extension [Nonempty X] [NormalSpace Y] [T2Space Y] (p : LocallyEuclidean X)
    (h : IsCompact A) :
    ∃ U : Set Y, ∃ w : A ⊆ U, IsOpen U ∧ ∃ f : C(U, X), ∀ x : A, q x = f ⟨x.val, w x.prop⟩ := by
 have t : ContinuousOn (extendFun q) A := continuousOn_iff_continuous_domRestrict.mpr (by rw [show A.domRestrict (extendFun q) = q from funext (extendFun_apply q)]; exact q.continuous); obtain ⟨U, p, H, f, W, e⟩ := extendsNear_compact p h (extendFun q) t; exact ⟨U, p, H, ⟨U.domRestrict f, W.domRestrict⟩, fun x => ((extendFun_apply q x).symm.trans (e x.prop).symm)⟩

end LocallyEuclidean
end

end OAI.Topology.HomologySphere

namespace OAI.Topology.HomologySphere

open Function Set Filter _root_.Topology TopologicalSpace SingularHomology SingularHomology.Chains
  HomotopyGroup HomotopyGroup.Hurewicz HomotopyGroup.SimplexBoundary
open scoped unitInterval
noncomputable section
namespace SimplexFace
variable {X : Type} [TopologicalSpace X] {n m l k : ℕ}

abbrev IndexMap (k m : ℕ) := Fin (k+1) ↪o Fin (m+1)

def inclusion (f : IndexMap k n) : C(Simplex k, Simplex n) :=
  ⟨_, Analysis.FunctionSimplex.stdSimplex.continuous_map (⇑f)⟩

lemma dim_le (f : IndexMap k n) : k ≤ n := by
  have h := Fintype.card_le_of_injective (⇑f) f.injective; simp at h; exact h

lemma inclusion_apply (f : IndexMap k n) (x : Simplex k) (i) :
    SimplexFace.inclusion f x (f i) = x i := by
  change Analysis.FunctionSimplex.stdSimplex.map _ x _ = _; simp [FunOnFinite.linearMap_apply_apply, Finset.filter_eq']

lemma inclusion_zero (f : IndexMap k n) (x : Simplex k) {j : Fin (n+1)} (t : j ∉ range f) :
    SimplexFace.inclusion f x j = 0 := by
 have h (i) : f i ≠ j := fun k => t ⟨i, k⟩; change Analysis.FunctionSimplex.stdSimplex.map _ x _ = _; simp [FunOnFinite.linearMap_apply_apply, h]

lemma inclusion_comp (f : IndexMap k l) (e : IndexMap l n) :
    (SimplexFace.inclusion e).comp (SimplexFace.inclusion f) = SimplexFace.inclusion (f.trans e) :=
  ContinuousMap.ext
    (fun
      s => by change Analysis.FunctionSimplex.stdSimplex.map _ (Analysis.FunctionSimplex.stdSimplex.map _ s) = Analysis.FunctionSimplex.stdSimplex.map _ s; rw [Analysis.FunctionSimplex.stdSimplex.map_comp_apply]; rfl)

def omitVertex (f : IndexMap (k+1) n) (i : Fin (k+2)) : IndexMap k n :=
  (Fin.succAboveOrderEmb i).trans f

lemma inclusion_facet (f : IndexMap (k+1) n) (i) :
    (SimplexFace.inclusion f).comp (facet i) = SimplexFace.inclusion (omitVertex f i) := by
  unfold omitVertex; rw [← inclusion_comp (Fin.succAboveOrderEmb i) f]; rfl

variable (y : X)

variable {B : Set (Simplex n)}

abbrev ContainedIn (f : IndexMap k n) := range (SimplexFace.inclusion f) ⊆ B

private lemma containedIn_omitVertex (f : IndexMap (k+1) n) (h : ContainedIn (B := B) f) (i) :
    ContainedIn (B := B) (omitVertex f i) := by
  rintro _ ⟨x, rfl⟩; rw [← inclusion_facet]; exact h (mem_range_self _)

lemma exists_interior_subface (f : IndexMap k n) (s : ContainedIn (B := B) f) (z : Simplex k) :
    ∃ l : ℕ, ∃ e : IndexMap l n, ContainedIn (B := B) e ∧ ∃ y : Simplex l,
      SimplexFace.inclusion f z = SimplexFace.inclusion e y ∧ y ∉ SimplexBoundary.boundary l := by
 induction k with
 | zero=> exact ⟨0,f,s,z,rfl, boundary_zero ▸ notMem_empty z⟩
 | succ k ih=> by_cases p:z∈ SimplexBoundary.boundary (k+1); obtain ⟨i,v⟩:=p; obtain ⟨x,rfl⟩:= (SimplexBoundary.mem_range_facet _ i).2 v; rw [show SimplexFace.inclusion f (facet i x)=SimplexFace.inclusion (omitVertex f i) x from DFunLike.congr_fun (inclusion_facet f i) x]; exact ih _ (containedIn_omitVertex f s i) x; exact ⟨k+1,f,s,z,rfl,p⟩

lemma exists_interior_face (x : Simplex n) :
    ∃ l : ℕ, ∃ e : IndexMap l n, ∃ y : Simplex l, x = SimplexFace.inclusion e y ∧ y ∉
      SimplexBoundary.boundary l := by
 let f := (OrderIso.refl (Fin (n+1))).toOrderEmbedding; obtain ⟨l, e, -, y, p, q⟩ := exists_interior_subface f (subset_univ _) x; exact ⟨l, e, y, (Analysis.FunctionSimplex.stdSimplex.map_id_apply x).symm.trans p, q⟩

private lemma range_eq_of_interior {i j} (f : IndexMap i n) (g : IndexMap j n) (x : Simplex i)
    (y : Simplex j) (p : x ∉ SimplexBoundary.boundary i) (q : y ∉ SimplexBoundary.boundary j)
    (s : SimplexFace.inclusion f x = SimplexFace.inclusion g y) :
    range f = range g := by
 have h {i} (f : IndexMap i n) (x:Simplex i) (p:x∉ SimplexBoundary.boundary i) : range f={i | inclusion f x i≠0}:= Set.ext (fun t=> by constructor; rintro ⟨i,rfl⟩ z; exact p ⟨i,(inclusion_apply f x i).symm.trans z⟩; intro h; exact not_not.mp fun k=> h (inclusion_zero f x k))
 rw [h f x p, h g y q, s]

private lemma dim_eq_of_range_eq (f : IndexMap k n) (g : IndexMap m n) (p : range f = range g) :
    k = m := by
 let a {k} (f : IndexMap k n) : Nat.card (range f)=k+1:= by rw [Nat.card_congr (Equiv.ofInjective f f.injective).symm, Nat.card_fin]
 rw [← Nat.add_left_inj (n := 1), ← a f, ← a g, p]

private lemma eq_of_range_eq (f g : IndexMap k n) (p : range f = range g) : f = g :=
  DFunLike.coe_injective ((f.strictMono.range_inj_of_wellFoundedLT g.strictMono).mp p)

private def restrictInclusion (f : IndexMap k n) (s : ContainedIn (B := B) f) : C(Simplex k, B) :=
  ⟨fun x => ⟨SimplexFace.inclusion f x, s (mem_range_self x)⟩, Continuous.subtype_mk
      (map_continuous _) _⟩

variable {x : X} {p : ℕ→Prop} (H : SimplexHomotopies x p n) (v : C(B, X)) (t : I)

def homotopyAt (f : IndexMap k n) (s : ContainedIn (B := B) f) (x : Simplex k) :=
  H.homotopy k (v.comp (restrictInclusion f s)) (t, x)

lemma homotopyAt_facet {f : IndexMap (k+1) n} (s : ContainedIn (B := B) f) (i) (x) :
    homotopyAt H v t f s (facet i x) = homotopyAt H v t (omitVertex f i)
      (containedIn_omitVertex f s i) x := by
 unfold homotopyAt; rw [H.on_facet k (dim_le f)]; have u : (v.comp (restrictInclusion f s)).comp (facet i) = v.comp (restrictInclusion (omitVertex f i) (containedIn_omitVertex f s i)) := ContinuousMap.ext (fun x => congrArg v (Subtype.ext (DFunLike.congr_fun (inclusion_facet f i) x))); rw [u]

private lemma homotopyAt_eq_of_interior {k j} (x : Simplex k) (f : IndexMap k n)
    (s : ContainedIn (B := B) f) (g : IndexMap j n) (r : ContainedIn (B := B) g) (y : Simplex j)
    (h : SimplexFace.inclusion f x = SimplexFace.inclusion g y)
    (q : y ∉ SimplexBoundary.boundary j) :
    homotopyAt H v t f s x = homotopyAt H v t g r y := by
 have u {k j} (a : IndexMap k n) (b : IndexMap j n) {x : Simplex k} {y : Simplex j}
     (p : x ∉ SimplexBoundary.boundary k) (q : y ∉ SimplexBoundary.boundary j)
     (k' : SimplexFace.inclusion a x = SimplexFace.inclusion b y) (s v') :
     homotopyAt H v t a s x = homotopyAt H v t b v' y := by
    have l := range_eq_of_interior a b _ _ p q k'; obtain rfl := dim_eq_of_range_eq a b l; obtain rfl := eq_of_range_eq a b l; rw [show x = y from DFunLike.ext _ _ (fun i => (inclusion_apply a x i).symm.trans ((DFunLike.congr_fun k' (a i)).trans (inclusion_apply a y i)))]
 induction k with
 | zero=> exact u f g (boundary_zero ▸ notMem_empty x) q h s r
 | succ k ih=> by_cases p:x∈ SimplexBoundary.boundary _; obtain ⟨i,w⟩:=p; obtain ⟨x,rfl⟩:=(mem_range_facet _ i).2 w; exact (homotopyAt_facet H v t s i x).trans (ih x _ _ ((DFunLike.congr_fun (inclusion_facet f i) x).symm.trans h)); exact u f g p q h _ _

lemma homotopyAt_agree {j} (x : Simplex k) (f : IndexMap k n) (s : ContainedIn (B := B) f)
    (g : IndexMap j n) (r : ContainedIn (B := B) g) (y : Simplex j)
    (h : SimplexFace.inclusion f x = SimplexFace.inclusion g y) :
    homotopyAt H v t f s x = homotopyAt H v t g r y := by
 obtain ⟨l, V, d, z, a, k⟩ := exists_interior_subface g r y; exact (homotopyAt_eq_of_interior H v t x f s V d z (h.trans a) k).trans (homotopyAt_eq_of_interior H v t y g r V d z a k).symm

abbrev Faces := Σ i : Fin (n+1), { f : IndexMap i n// ContainedIn (B := B) f }

private instance finite_faces : Finite (Faces (B := B)) := by
  have (i : Fin (n+1)) : Finite (IndexMap i n) := Finite.of_injective (fun x : IndexMap i n => ⇑x) DFunLike.coe_injective; infer_instance

private abbrev FaceCylinders (B : Set (Simplex n)) := Σ i : Faces (B := B), (I × Simplex i.1.val)

private def glue : C(FaceCylinders B, I × B) := by
 exact ⟨fun x => (x.2.1, restrictInclusion x.1.2.val x.1.2.prop x.2.2),
     continuous_sigma (fun x => continuous_fst.prodMk
       ((restrictInclusion x.2.val x.2.prop).continuous.comp continuous_snd))⟩

def IsFaceUnion (B : Set (Simplex n)) : Prop :=
  ∀ x ∈ B, ∃ k, ∃ f : IndexMap k n, x ∈ range (SimplexFace.inclusion f) ∧ ContainedIn (B := B) f

private lemma isQuotientMap_glue (t : IsFaceUnion B) : IsQuotientMap (glue (B := B)) := by
 apply IsQuotientMap.of_surjective_continuous _ (map_continuous _); rintro ⟨i, x, h⟩; obtain ⟨k, f, ⟨y, rfl⟩, p⟩ := t x h; exact ⟨⟨⟨⟨k, Nat.lt_succ_of_le (dim_le f)⟩, f, p⟩, i, y⟩, rfl⟩

private def faceHomotopy : C(FaceCylinders B, X) :=
  ⟨fun x => homotopyAt H v x.2.1 x.1.2.val x.1.2.prop x.2.2, continuous_sigma
      (fun x => (H.homotopy x.1.val (v.comp (restrictInclusion x.2.val x.2.prop))).continuous)⟩

private lemma faceHomotopy_factors : FactorsThrough (faceHomotopy H v) glue := by
 rintro ⟨x, i, l⟩ ⟨y, j, k⟩ h; obtain rfl : i = j := congrArg Prod.fst h; exact homotopyAt_agree H v i l x.2.val x.2.prop y.2.val y.2.prop k (congrArg (fun x : I× B => x.2.val) h)
include H
lemma nullhomotopic (p0 : ∀ i ≤ n, p i) (t : IsFaceUnion B) :
    Nonempty (v.Homotopy (ContinuousMap.const _ x)) := by
 let u := (isQuotientMap_glue t).lift (faceHomotopy H v) (faceHomotopy_factors H v); have S : u.comp glue = faceHomotopy H v := (isQuotientMap_glue t).lift_comp _ _; have K {k} (f : IndexMap k n) (r : ContainedIn (B := B) f) (i : I) (z : Simplex k) : u (i, ⟨SimplexFace.inclusion f z, r (mem_range_self z)⟩) = H.homotopy k (v.comp (restrictInclusion f r)) (i, z) := DFunLike.congr_fun S (show FaceCylinders B from ⟨⟨⟨k, Nat.lt_succ_of_le (dim_le f)⟩, f, r⟩, i, z⟩);
 refine ⟨u, ?_, ?_⟩; rintro ⟨x, h⟩; obtain ⟨l, f, ⟨y, rfl⟩, r⟩ := t x h; exact (K f r 0 y).trans (H.at_zero _ (dim_le f) _ y); rintro ⟨x, h⟩; obtain ⟨l, f, ⟨y, rfl⟩, r⟩ := t x h; exact (K f r 1 y).trans (H.at_one _ (dim_le f) (p0 _ (dim_le f)) _ y)

end SimplexFace
end

end OAI.Topology.HomologySphere
