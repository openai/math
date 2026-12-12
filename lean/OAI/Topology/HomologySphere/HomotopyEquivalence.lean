import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.MetricSpace.Kuratowski
import Mathlib.Topology.Metrizable.Urysohn
import OAI.Topology.HomologySphere.NeighborhoodExtension
import OAI.Topology.LocalHomology
import OAI.Topology.PuncturedPlane

/-!
Puncturing a simply connected homology four-sphere gives a simply connected acyclic space. The
exterior of a chart disk contracts, and collapsing it gives a homotopy equivalence with the
four-sphere.
-/

namespace OAI.Topology.HomologySphere.SphereModel

noncomputable section
open Function Set _root_.Topology
open scoped Manifold ContDiff

abbrev Space4 := EuclideanSpace ℝ (Fin 4)

abbrev Sphere4 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

local instance ambient_finrank : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) := ⟨by simp⟩

end

end OAI.Topology.HomologySphere.SphereModel

namespace OAI.Topology.HomologySphere

open Set Function Filter _root_.Topology TopologicalSpace Metric
open SingularHomology SingularHomology.Chains HomotopyGroup HomotopyGroup.Hurewicz SimplexFace
open scoped unitInterval
noncomputable section
variable {X : Type} [TopologicalSpace X]
section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {n : ℕ} (p : Fin (n+1) → V) (K : Set V) (r : ℝ)

private abbrev SupportedNear (H : Simplex n) (x : V) := ∀ i : Fin (n+1), H i ≠ 0→ p i ∈ ball x r

private def nerve := {x : Simplex n| ∃ y∈K, SupportedNear p r x y }

omit [NormedSpace ℝ V] in
private lemma nerve_isFaceUnion : SimplexFace.IsFaceUnion (nerve p K r) := by
 rintro x ⟨y, v, h⟩; obtain ⟨k, f, a, H, b⟩ := SimplexFace.exists_interior_face x; refine ⟨k, f, ⟨a, H.symm⟩, ?_⟩; rintro _ ⟨c, rfl⟩; refine ⟨y, v, fun i t => ?_⟩; by_cases v : i ∈ range f; obtain ⟨j, rfl⟩ := v; exact h _ (by rw [H, inclusion_apply]; exact fun t => b ⟨_, t⟩); exact (t (inclusion_zero f c v)).elim

private def barycenter (x : Simplex n) := ∑ i, x i • p i

private lemma continuous_barycenter : Continuous (barycenter p) := by
  apply continuous_finsetSum; intro i _; exact (((continuous_apply i).comp continuous_subtype_val).smul continuous_const)

private lemma barycenter_mem_ball (x : Simplex n) (v : V) (t : SupportedNear p r x v) :
    barycenter p x ∈ ball v r := by
 unfold barycenter; rw [← finsum_eq_sum_of_fintype]; exact (convex_ball v r).finsum_mem (fun i => Analysis.FunctionSimplex.stdSimplex.zero_le x i) (by rw [finsum_eq_sum_of_fintype]; exact Analysis.FunctionSimplex.stdSimplex.sum_eq_one x) t

namespace NerveApproximation
variable {K r} {p}

omit [NormedSpace ℝ V] in
private lemma exists_ball_cover (t : IsCompact K) (v : K.Nonempty) (r : ℝ) (h : 0 < r) :
    ∃ n : ℕ, ∃ p : Fin (n+1)→ V, ∀ y ∈ K, ∃ i, y ∈ ball (p i) r := by
 classical
 obtain ⟨x, l⟩ := v; obtain ⟨W, k⟩ := t.elim_finite_subcover (fun y : K => ball y.val r) (fun _ => isOpen_ball) (fun y p => mem_iUnion.mpr ⟨⟨y, p⟩, mem_ball_self h⟩)
 obtain ⟨p, w, e⟩ := mem_iUnion₂.mp (k l); have t : Fintype.card W ≠ 0 := (Fintype.card_pos_iff.mpr ⟨⟨p, w⟩⟩).ne'; obtain ⟨n, t⟩ := Nat.exists_eq_succ_of_ne_zero t; let F := Fintype.equivFinOfCardEq t; refine ⟨n, fun i => (F.symm i).val.val, fun y t => ?_⟩; obtain ⟨p, w, l⟩ := mem_iUnion₂.mp (k t); refine ⟨F ⟨p, w⟩, ?_⟩; dsimp only; rw [Equiv.symm_apply_apply]; exact l

omit [NormedSpace ℝ V] in
private lemma exists_nerve_map (t : IsCompact K) (h : ∀ y ∈ K, ∃ i, y ∈ ball (p i) r) :
    ∃ f : C(K, Simplex n), ∀ x : K, SupportedNear (n := n) p r (f x) x.val := by
 let : CompactSpace (↥K):= isCompact_iff_compactSpace.mp t; let U(i: Fin (n+1)) := {x:K| x.val∈ ball (p i) r}; obtain ⟨f,u⟩:= PartitionOfUnity.exists_isSubordinate (X:=↥K) isClosed_univ U (fun i=> isOpen_ball.preimage continuous_subtype_val) (fun x _=> mem_iUnion.mpr (h x.val x.prop));
 let g(x : K) : Simplex n := ⟨fun i => f i x, fun i => f.nonneg _ _, by rw [← finsum_eq_sum_of_fintype]; exact f.sum_eq_one (mem_univ x)⟩; refine ⟨⟨g, Continuous.subtype_mk (continuous_pi fun i => (f i).continuous) _⟩, fun x i t => Metric.mem_ball_comm.mpr ?_⟩; exact u i (subset_closure t)

private lemma factors_up_to_homotopy {U : Set V} (e : IsOpen U) (a : IsCompact K) (c : K.Nonempty)
    (h : K ⊆ U) :
    ∃ k : ℕ, ∃ B : Set (Simplex k), SimplexFace.IsFaceUnion B ∧ ∃ (f : C(K, B)) (g : C(B, U)),
      Nonempty ((ContinuousMap.inclusion h).Homotopy (g.comp f)) := by
 obtain ⟨r, w, t⟩ := a.exists_thickening_subset_open e h; obtain ⟨n, p, l⟩ := exists_ball_cover a c _ w; obtain ⟨f, u⟩ := exists_nerve_map a l; let y(x : Simplex n) := barycenter p x; let B := nerve p K r; have H (v : K) : ball v.val r ⊆ U := fun x a => t (mem_thickening_iff.mpr ⟨v.val, v.prop, a⟩); let g : C(B, U) := ⟨fun x => ⟨y x.val, by have w : ∃ y ∈ K, SupportedNear p r x.val y := x.prop; obtain ⟨Z, W, k⟩ := w; exact H ⟨Z, W⟩ (barycenter_mem_ball p r _ _ k)⟩, by apply Continuous.subtype_mk; exact (continuous_barycenter p).comp continuous_subtype_val⟩; let L : C(K, B) := ⟨fun x => ⟨f x, x.val, x.prop, u x⟩, f.continuous.subtype_mk _⟩; have M (v : K) : (g (L v)).val ∈ ball v.val r := barycenter_mem_ball p r _ _ (u v)
 let Q(x : I× K) : U :=
   ⟨(1-x.1.val)• x.2.val+x.1.val • (g (L x.2)).val, H x.2 (convex_ball x.2.val r (mem_ball_self w)
         (M x.2) (unitInterval.one_minus_nonneg _) x.1.prop.1 (by simp))⟩
 refine ⟨n, B, nerve_isFaceUnion p K r, L, g, ?_⟩
 exact ⟨{ toContinuousMap := ⟨Q, by unfold Q; fun_prop⟩
          map_zero_left x := Subtype.ext (by change (1-(0 : ℝ))•_+(0 : ℝ)•_ = _; simp)
          map_one_left x:= Subtype.ext (by change (1-(1:ℝ))•_+(1:ℝ)•_= _; simp) }⟩

variable (x : X)

omit [NormedSpace ℝ V] in
private lemma nullhomotopic_of_empty (f : C(K, X)) (h : K=∅) :
    Nonempty (f.Homotopy (ContinuousMap.const _ x)) := by
  subst K; have r : f = ContinuousMap.const _ x := ContinuousMap.ext (fun v => False.elim v.prop); exact ⟨(ContinuousMap.Homotopy.refl f).cast rfl r⟩

lemma nullhomotopic_on_compact (f : C(K, X)) (k : IsCompact K) (v : LocallyEuclidean X)
    (t : ∀ n, Nonempty (SimplexHomotopies x (fun _ => True) n)) :
    Nonempty (f.Homotopy (ContinuousMap.const _ x)) := by
 cases K.eq_empty_or_nonempty with
 | inl h=> exact nullhomotopic_of_empty x f h
 | inr p=> have : Nonempty X:=⟨x⟩; obtain ⟨U,w,k',F,e⟩:= LocallyEuclidean.exists_continuous_extension f v k; obtain ⟨n,B,g,D,H,w⟩:= factors_up_to_homotopy k' k p w;
           let Q : C(B, X) := F.comp H; let P := SimplexFace.nullhomotopic (t n).some Q (fun _ _ => trivial) g
           have L : f.Homotopic (Q.comp D):= by have eq : f= F.comp (ContinuousMap.inclusion ‹K⊆U›):= ContinuousMap.ext e; rw [eq]; exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl F) w
           exact ContinuousMap.Homotopic.trans L (ContinuousMap.Homotopic.comp P
               (ContinuousMap.Homotopic.refl D))

end NerveApproximation
end

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
namespace LocallyEuclidean
variable (p : LocallyEuclidean X) (x : X)
include p
theorem nullhomotopic_of_simplex_contractions (t : ∀ n,
      Nonempty (SimplexHomotopies x (fun _ => True) n)) (f : C(Z, X)) :
    Nonempty (f.Homotopy (ContinuousMap.const _ x)) := by
 let := TopologicalSpace.metrizableSpaceMetric Z; let g := kuratowskiEmbedding Z; let S := range g; have H0 : IsEmbedding g := (kuratowskiEmbedding.isometry Z).isEmbedding; let h : Z ≃ₜ S := H0.toHomeomorph; let F : C(S, X) := f.comp ⟨h.symm, h.symm.continuous⟩; let w : C(Z, S) := ⟨h, h.continuous⟩
 have A : f=F.comp w:= by apply ContinuousMap.ext; intro x; change _= f (h.symm (h x)); rw [Homeomorph.symm_apply_apply]
 exact (A ▸ ContinuousMap.Homotopic.comp (NerveApproximation.nullhomotopic_on_compact x F
       (isCompact_range H0.continuous) p t) (ContinuousMap.Homotopic.refl w))

variable [SimplyConnectedSpace X]

lemma nullhomotopic_of_acyclic (Y0 : ∀ i, Subsingleton (Homology ℤ X (i+1))) (f : C(Z, X)) :
    Nonempty (f.Homotopy (ContinuousMap.const _ x)) :=
  p.nullhomotopic_of_simplex_contractions x (Hurewicz.contractions_of_acyclic x Y0) f

end LocallyEuclidean
end

end OAI.Topology.HomologySphere

namespace OAI.Topology.HomologySphere

open Function Set Filter _root_.Topology TopologicalSpace Metric VanKampen
open scoped VanKampen Function unitInterval
noncomputable section
variable {X : Type} [TopologicalSpace X] {U V : Set X}

theorem pathConnected_of_cover [PreconnectedSpace X] [LocallyPathConnectedSpace X] (p : IsOpen U)
    (q : IsOpen V) (t : U∪ V = univ) (h : IsPathConnected (U∩V)) :
    IsPathConnected U := by
 apply p.isConnected_iff_isPathConnected.mp; refine ⟨h.nonempty.mono inter_subset_left, isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
 intro x y hx hy u r; have a {x y : Set X} (hx : IsOpen x) (hy : IsOpen y) (u : U ⊆ x∪ y) (r : U∩ (x∩y)=∅) (d : U∩V ⊆ x) : U ⊆ x := by
   let G:=(x∩ U)∪ V; let H:= y∩ U; have k{a:X} (v : a∈x) (h : a∈H) : False:= show a ∈ (∅:Set X) from r ▸ (show a∈ U∩(x∩y) from ⟨h.2,v,h.1⟩); have z : Disjoint G H:= disjoint_left.mpr (fun a r h=> r.elim (fun v=> k v.1 h) (fun v=> k (d ⟨h.2,v⟩) h)); have l : (univ:Set X)⊆ G∪H:= fun v _=> (show v∈ U∪V from t ▸ mem_univ _).elim (fun t=> (u t).elim (fun p=> Or.inl (.inl ⟨p,t⟩)) (fun p=> Or.inr ⟨p,t⟩)) (fun v=> Or.inl (.inr v)); rcases IsPreconnected.subset_or_subset ((hx.inter p).union q) (hy.inter p) z l isPreconnected_univ with l|l
   · exact fun x t => (u t).resolve_right (fun p => disjoint_left.mp z (l (mem_univ x)) ⟨p, t⟩)
   obtain ⟨x, z'⟩ := h.nonempty; exact (k (d z') (l (mem_univ x))).elim
 rcases isPreconnected_iff_subset_of_disjoint.mp h.isConnected.isPreconnected x y hx hy (inter_subset_left.trans u) (eq_empty_iff_forall_notMem.mpr fun a b=> (show a∈ (∅:Set X) from r ▸ ⟨b.1.1,b.2⟩)) with k|k; exact Or.inl (a hx hy u r k); exact Or.inr (a hy hx (union_comm x y ▸ u) (by rw [inter_comm y x,r]) k)

section

private lemma simplyConnected_of_subsingleton (x : X) [PathConnectedSpace X]
    (s : Subsingleton (Loops X x)) :
    SimplyConnectedSpace X := by
 rw [simply_connected_iff_paths_homotopic]; refine ⟨inferInstance,fun a b=>⟨fun p q=>?_⟩⟩; let u:= Transport.chosenPath x a; let v:=Transport.chosenPath b x; have e : u ▷ p ▷ v=u ▷ q ▷ v := congrArg ofLoop (show toLoop (u ▷ p ▷ v)= toLoop (u ▷ q ▷ v) from Subsingleton.elim ..); calc
     _ = u.symm ▷ (u ▷ p ▷ v) ▷ v.symm := by simp
     _ = _ := by rw [e]; simp

private def twoSetCover [PathConnectedSpace (↥U)] [PathConnectedSpace (↥V)]
    [PathConnectedSpace (↥(U∩V))] (p : IsOpen U) (q : IsOpen V) (e : U∪ V = univ) :
    StarCover Unit Unit X := by
 let x := Classical.arbitrary (↥(U∩V)); exact {
 U := U
 isOpen_center := p
 V _ := V
 isOpen_satellite _ := q
 E _ _ := U∩V
 edge_subset_center _ _ := inter_subset_left
 edge_subset_satellite _ _ := inter_subset_right
 isOpen_edge _ _ := p.inter q
 center := ⟨x.val, x.prop.1⟩
 satellitePt _ := ⟨x.val, x.prop.2⟩
 edgePt _ _ := x
 preferred := ()
 centerPath := fun _ _ => Transport.chosenPath ..
 satellitePath := fun _ _ => Transport.chosenPath ..
 cover_inter h p := ⟨(), h, p⟩
 cover z := (show z ∈ U∪ V from e ▸ mem_univ _).imp_right (fun v => ⟨(), v⟩)
 disjoint_satellites _ _ h := (h (Subsingleton.elim ..)).elim
 disjoint_edges _ _ _ h := (h (Subsingleton.elim ..)).elim
 pathConnected_center := inferInstance
 pathConnected_satellite _ := inferInstance
 pathConnected_edge _ _ := inferInstance }

private lemma subsingleton_loops (Y : Type*) [TopologicalSpace Y] [SimplyConnectedSpace Y] (z : Y) :
    Subsingleton (Loops Y z) := inferInstance

lemma simplyConnected_union [SimplyConnectedSpace (↥U)] [SimplyConnectedSpace (↥V)] (p : IsOpen U)
    (q : IsOpen V) (e : U∪ V = univ) [PathConnectedSpace (↥(U∩V))] :
    SimplyConnectedSpace X := by
 let b := twoSetCover p q e; have h : MonoidHom.id (Loops X b.basepoint) = (1 : Loops X b.basepoint →* Loops X b.basepoint) := by
   apply StarCover.unique_lift (P := b); have : Subsingleton b.CenterGroup := subsingleton_loops (↥U) _; ext z; rw [Subsingleton.elim z 1, map_one, map_one]; intro i; have : Subsingleton (b.SatelliteGroup i) := subsingleton_loops (↥V) _; ext z; rw [Subsingleton.elim z 1, map_one, map_one]; intro i j; rw [Subsingleton.elim j b.preferred, b.preferred_letter_eq_one, map_one, map_one]
 let := b.pathConnected; exact simplyConnected_of_subsingleton _ ⟨fun x y => (show x = 1 from DFunLike.congr_fun h x).trans (show y = 1 from DFunLike.congr_fun h y).symm⟩

lemma simplyConnected_of_cover [SimplyConnectedSpace X] [PathConnectedSpace (↥V)]
    [LocallyPathConnectedSpace X] (p : IsOpen U) (q : IsOpen V) (e : U∪ V = univ)
    [SimplyConnectedSpace (↥(U∩V))] :
    SimplyConnectedSpace (↥U) := by
 let k : PathConnectedSpace (↥U) := isPathConnected_iff_pathConnectedSpace.mp (pathConnected_of_cover p q e (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)); let b := twoSetCover p q e; suffices e : Subsingleton b.CenterGroup from simplyConnected_of_subsingleton (X:=↥U) (show ↥U from b.center) e
 let l := MonoidHom.id b.CenterGroup; obtain ⟨F, v, t⟩ := StarCover.exists_lift (P := b) (f := l) (g := fun _ => 1) (l := fun _ _ => 1) (by refine ⟨fun _ => rfl, ?_⟩; intro i j h; have : Subsingleton (Loops (b.E i j) (b.edgePt i j)) := subsingleton_loops (↥(U∩V)) _; rw [Subsingleton.elim h 1, map_one, map_one, map_one, map_one, map_one]; rfl); have u (x : b.CenterGroup) := DFunLike.congr_fun v x; exact ⟨fun x y => (u x).symm.trans ((congrArg F (Subsingleton.elim (b.fromU x) (b.fromU y))).trans (u y))⟩

end

abbrev Model4 := ℝ × (Fin 3→ℝ)

abbrev punctured (p : X) : Set X := {p}ᶜ

def puncturedModel := punctured (0 : Model4)

namespace puncturedModel
local notation "G" => (Fin 3→ℝ)

private def right : Set Model4 := {x | 0<x.1 ∨ x.2 ≠ 0}

private lemma isOpen_right : IsOpen right :=
  (isOpen_lt continuous_const continuous_fst).union (isOpen_ne_fun continuous_snd continuous_const)

private def basepoint : Model4 := (1, 0)

private lemma basepoint_mem_right : basepoint ∈ right := Or.inl zero_lt_one

private lemma right_subset : right ⊆ puncturedModel := by
  rintro ⟨x, y⟩ h (v : (x, y) = (0 : Model4)); obtain rfl : x = 0 := congrArg Prod.fst v; obtain rfl : y = 0 := congrArg Prod.snd v; exact h.elim (fun p => lt_irrefl (0 : ℝ) p) (fun p => p rfl)

private lemma contractible_right : ContractibleSpace (↥right) := by
 apply StarConvex.contractibleSpace (x:=basepoint) _ ⟨basepoint,basepoint_mem_right⟩; rintro ⟨s,v⟩ p a b k e r; by_cases w : b=0; rw [w, show a=1 from (add_zero a) ▸ (show a+0=1 from w ▸ r), zero_smul,one_smul,add_zero]; exact basepoint_mem_right; rcases p with h|h; left; change 0<a*1+b*s; have g : 0<b:= lt_of_le_of_ne e (Ne.symm w); have h' : 0<s:=h; nlinarith
 right; change a • (0 : G)+ b • v ≠ 0; rw [smul_zero, zero_add]; exact smul_ne_zero w h

private def reflection : Model4 ≃ₜ Model4 := Homeomorph.neg Model4

private def left : Set Model4 := reflection ⁻¹' right

private def leftHomeomorphRight : (↥left)≃ₜ(↥right) := reflection.subtype (fun _ => Iff.rfl)

private lemma left_subset : left ⊆ puncturedModel := by
  intro x p a; obtain rfl : x = (0 : Model4) := a; exact right_subset p (show reflection 0 = (0 : Model4) from neg_zero)

private instance pathConnected_punctured : PathConnectedSpace (punctured (0 : G)) :=
  isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_singleton_of_one_lt_rank (E := G)
      (by rw [← Module.finrank_eq_rank]; norm_num) _)

private lemma right_inter_left : right∩ left={x:Model4|x.2≠0}:= by ext x; change (_∨ _)∧ (0< -x.1 ∨ -x.2≠0) ↔ x.2≠ 0; rw [neg_ne_zero]; exact ⟨fun ⟨v,q⟩=> v.elim (fun h=> q.resolve_left (fun q=> by linarith)) id, fun d=>⟨.inr d,.inr d⟩⟩

private lemma pathConnected_inter : IsPathConnected (right∩ left):= by rw [right_inter_left,show {x:Model4|x.2≠0}=univ×ˢ punctured (0:G) from Set.ext fun x=> (and_iff_right (mem_univ (x:Model4).1)).symm]; exact (show IsPathConnected (univ:Set ℝ) from isPathConnected_univ).prod ( (isPathConnected_iff_pathConnectedSpace (F:=punctured (0:G))).mpr inferInstance)

lemma simplyConnected : SimplyConnectedSpace (↥puncturedModel) := by
 let U := (fun x : puncturedModel => x.val) ⁻¹' right; let V := (fun x : puncturedModel => x.val) ⁻¹' left
 have : ContractibleSpace (↥U) := (Subspaces.restrictSetHomeomorph right_subset).contractibleSpace_iff.mpr contractible_right; have : ContractibleSpace (↥V) := ((Subspaces.restrictSetHomeomorph left_subset).trans leftHomeomorphRight).contractibleSpace_iff.mpr contractible_right; have oV : IsOpen left := isOpen_right.preimage reflection.continuous
 have : PathConnectedSpace (↥(U∩ V)) := by
   have w : U∩ V = Subspaces.restrictSet (right∩left) puncturedModel := rfl; rw [w]; have : PathConnectedSpace (↥(right∩left)) := isPathConnected_iff_pathConnectedSpace.mp pathConnected_inter; let v := Subspaces.restrictSetHomeomorph (s := right∩left) (t := puncturedModel) (inter_subset_left.trans right_subset); exact v.symm.surjective.pathConnectedSpace v.symm.continuous
 refine simplyConnected_union (U:=U) (V:=V) (isOpen_right.preimage continuous_subtype_val) (oV.preimage continuous_subtype_val) (eq_univ_of_forall ?_); rintro ⟨⟨x,y⟩,l⟩; by_cases a:y=0; swap; exact Or.inl (.inr a); subst y; have t:x≠0:= fun v=> l (Prod.ext v rfl); rcases lt_or_gt_of_ne t with v|v; exact Or.inr (.inl (neg_pos.mpr v)); exact Or.inl (.inl v)

end puncturedModel
end

end OAI.Topology.HomologySphere

namespace OAI.Topology.HomologySphere

open Function Set Filter _root_.Topology TopologicalSpace Metric VanKampen
open scoped VanKampen Function unitInterval
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X]
open LocalHomology SingularHomology SingularHomology.Chains LocalHomology.RelativeChains

structure EuclideanChart (X : Type) [TopologicalSpace X] where
 f : Model4 → X
 openEmbedding : IsOpenEmbedding f

namespace EuclideanChart
variable (s : HomologySphere.EuclideanChart X)

abbrev center := s.f 0

abbrev image : Set X := range s.f

abbrev puncturedDomain : Set X := punctured s.center

omit [T2Space X] in
lemma punctured_union_image : s.puncturedDomain∪ s.image = univ :=
  eq_univ_of_forall
    fun x => by by_cases v : x = s.f 0; subst x; exact Or.inr (mem_range_self _); exact Or.inl v

omit [T2Space X] in
lemma image_punctured : s.f '' (punctured (0 : Model4)) = s.puncturedDomain∩ s.image := by
 ext x; constructor; rintro ⟨x, v, rfl⟩; exact ⟨fun e => v (s.openEmbedding.injective e), mem_range_self x⟩; rintro ⟨t, x, rfl⟩; exact ⟨x, fun v => t (congrArg _ v), rfl⟩

variable (h : HasCharts X (3+1))
variable [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
include h
omit h [CompactSpace X] in
lemma simplyConnected_punctured : SimplyConnectedSpace (↥ s.puncturedDomain) := by
 let : ContractibleSpace (↥ s.image):= s.openEmbedding.isEmbedding.toHomeomorph.symm.contractibleSpace; have : SimplyConnectedSpace (↥(s.puncturedDomain∩ s.image)):= by rw [← s.image_punctured]; exact (s.openEmbedding.isEmbedding.homeomorphImage (punctured (0:Model4))).toHomotopyEquiv.simplyConnectedSpace_iff.mp puncturedModel.simplyConnected
 exact simplyConnected_of_cover isOpen_compl_singleton s.openEmbedding.isOpen_range
   s.punctured_union_image

variable (t : ∀ i, i+1 ≠ 4→ Subsingleton (Homology ℤ X (i+1)))
include t
lemma bijective_to_localHomology (n : ℕ) :
    Bijective ((supportedComplex ℤ s.puncturedDomain).projection.homologyMap (n+1)) := by
 by_cases h₄ : n = 3; subst n; exact Orientation.bijective_toLocalHomology ℤ h s.center
 have : Subsingleton ((singularComplex ℤ X).Homology (n+1)) := t n (by omega); have : Subsingleton ((supportedComplex ℤ s.puncturedDomain).quotientComplex.Homology (n+1)) := HomologyWithSupport.subsingleton_off_dimension ℤ h s.center _ (by omega); exact ⟨fun x y _ => Subsingleton.elim .., fun x => ⟨0, Subsingleton.elim ..⟩⟩

lemma acyclic_punctured (n : ℕ) : Subsingleton (Homology ℤ (↥ s.puncturedDomain) (n+1)) := by
 let U : Set X := s.puncturedDomain; let A := supportedComplex ℤ U; let v := bijective_to_localHomology s h t n; let p := bijective_to_localHomology s h t (n+1); have e : A.shortExact.connecting (n+1) = 0 := (LinearMap.surjective_iff_eq_zero_of_exact (A.shortExact.exact_right _)).1 p.2
 have f : A.inclusion.homologyMap (n+1) = 0 :=
   (LinearMap.injective_iff_eq_zero_of_exact (A.shortExact.exact_middle _)).1 v.1
 have i := (LinearMap.injective_iff_eq_zero_of_exact (A.shortExact.exact_left _)).2 e; have : Subsingleton (A.complex.Homology (n+1)) := ⟨fun x y => i (by rw [f]; rfl)⟩; exact (Relative.subspaceEquiv ℤ U (n+1)).injective.subsingleton
omit t
omit [T2Space X] [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
lemma locallyEuclidean_open {V : Set X} (o : IsOpen V) : LocallyEuclidean (↥V) := by
 intro x; obtain ⟨f,t⟩:= h x.val; let e:= f.prop.toOpenPartialHomeomorph f.val; let : Nonempty V:= ⟨x⟩; let K:= o.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _; have l : x ∈ K.source:= by rw [show K.source=univ from o.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _]; exact mem_univ _
 have k : K x = x.val := rfl; refine ⟨4, K.trans e.symm, l, ?_⟩; change K x ∈ e.target; rw [k]; exact f.prop.toOpenPartialHomeomorph_target _ ▸ t

include t in
/-- Every continuous map from a compact metrizable space into the punctured space is nullhomotopic. -/
lemma nullhomotopic_punctured {Z : Type} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
    [SecondCountableTopology Z] (x : s.puncturedDomain) (f : C(Z, s.puncturedDomain)) :
    Nonempty (f.Homotopy (.const _ x)) := by
  have := simplyConnected_punctured s; exact LocallyEuclidean.nullhomotopic_of_acyclic (locallyEuclidean_open h isOpen_compl_singleton) x (acyclic_punctured s h t) f

omit [T2Space X] [CompactSpace X] [LocallyPathConnectedSpace X] in
lemma exists_chart : Nonempty (HomologySphere.EuclideanChart X) := by
 let x := Classical.arbitrary X; obtain ⟨f, t⟩ := h x; let g := (DimensionShift.splitCoordinate 3).symm; exact ⟨⟨f.val ∘ g, f.prop.comp g.isOpenEmbedding⟩⟩

end EuclideanChart
end

end OAI.Topology.HomologySphere

namespace OAI.Topology.HomologySphere

open Function Set Filter _root_.Topology TopologicalSpace Metric
open scoped unitInterval
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X]
open LocalHomology SingularHomology SingularHomology.Chains LocalHomology.RelativeChains
  HomotopyGroup HomotopyGroup.Hurewicz
namespace EuclideanChart
variable (s : HomologySphere.EuclideanChart X)

abbrev unitBall : Set Model4 := ball 0 1

abbrev unitDisk : Set Model4 := closedBall 0 1

abbrev disk := s.f '' unitDisk

abbrev interior := s.f '' unitBall

abbrev exterior := (s.interior)ᶜ

abbrev diskHomeomorph : unitDisk≃ₜ (↥s.disk) := s.openEmbedding.isEmbedding.homeomorphImage unitDisk

omit [T2Space X] in
lemma diskHomeomorph_apply (y : unitDisk) : (s.diskHomeomorph y).val = s.f y.val := rfl

omit [T2Space X] in
lemma mem_interior {x} : s.f x ∈ s.interior ↔ ‖x‖ < 1 := by
  rw [interior, s.openEmbedding.injective.mem_set_image]; exact mem_ball_zero_iff

omit [T2Space X] in
lemma mem_exterior {x} : s.f x ∈ s.exterior ↔ 1 ≤ ‖x‖ := (not_congr (mem_interior s)).trans not_lt

omit [T2Space X] in
lemma exterior_subset_punctured : s.exterior ⊆ s.puncturedDomain := by
  intro x k v; obtain rfl : x = s.f 0 := v; exact k (mem_image_of_mem _ (mem_ball_self zero_lt_one))

omit [T2Space X] in
lemma interior_subset_disk : s.interior ⊆ s.disk := image_mono ball_subset_closedBall

omit [T2Space X] in
lemma disk_union_exterior : s.disk∪s.exterior = univ :=
  eq_univ_of_forall
    (fun
      x => by by_cases t : x ∈ s.interior; exact Or.inl (s.interior_subset_disk t); exact Or.inr t)

lemma isClosed_disk : IsClosed s.disk :=
  (isCompact_closedBall (x := 0) (r := 1) |>.image s.openEmbedding.continuous).isClosed

omit [T2Space X] in
lemma isOpen_interior : IsOpen s.interior := s.openEmbedding.isOpenMap unitBall isOpen_ball

omit [T2Space X] in
lemma isClosed_exterior : IsClosed s.exterior := s.isOpen_interior.isClosed_compl

omit [T2Space X] in
lemma exterior_nonempty (s : HomologySphere.EuclideanChart X) : s.exterior.Nonempty := by
  obtain ⟨x, h⟩ := (NormedSpace.sphere_nonempty.mpr  (zero_le_one (α := ℝ)) : (sphere (0 : Model4) 1).Nonempty); exact ⟨s.f x, (mem_exterior ..).2 (by rw [mem_sphere_zero_iff_norm] at h; rw [h])⟩

lemma exists_retraction :
    ∃ f : C(s.puncturedDomain, s.exterior), ∀ x : s.exterior,
      f ⟨x.val, s.exterior_subset_punctured x.prop⟩ = x := by
 let U : Set s.puncturedDomain := Subspaces.restrictSet s.exterior s.puncturedDomain; let V : Set s.puncturedDomain := Subspaces.restrictSet s.disk s.puncturedDomain; have p : V∪U = univ := eq_univ_of_forall (fun x => show x.val ∈ s.disk∪s.exterior from s.disk_union_exterior ▸ mem_univ _); let T : C(U, s.exterior) := ⟨Subspaces.restrictSetHomeomorph s.exterior_subset_punctured, (Subspaces.restrictSetHomeomorph ..).continuous⟩
 let k (x : V) : Model4 := (s.diskHomeomorph.symm (⟨x.val.val, x.prop⟩ : s.disk)).val
 have H (x : V) : s.f (k x) = x.val.val :=
   (s.diskHomeomorph_apply _).symm.trans (congrArg Subtype.val
       (s.diskHomeomorph.apply_symm_apply ..))
 have i(x : V) : ‖k x‖ ≠ 0 :=
   fun y => x.val.prop (show x.val.val = s.f 0 from H x ▸ (congrArg s.f (norm_eq_zero.mp y)))
 have L : Continuous k:= by unfold k; fun_prop
 let y : C(V, s.exterior) :=
   ⟨fun x => ⟨s.f (‖k x‖⁻¹ • k x), (s.mem_exterior).2
         (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (i x)])⟩,
       Continuous.subtype_mk (s.openEmbedding.continuous.comp (((L.norm).inv₀ i).smul L)) _⟩
 have W (x : s.puncturedDomain) (v : x ∈ V) (t : x ∈ U) : y ⟨x, v⟩ = T ⟨x, t⟩ := by
   let X' : V := ⟨x, v⟩; have a : 1 ≤ ‖k X'‖ := s.mem_exterior |>.1 ((show s.f (k X') = x.val from H _ ) ▸ t)
   have b : ‖k X'‖ ≤ 1 := (mem_closedBall_zero_iff).mp (s.diskHomeomorph.symm (⟨x.val, v⟩ : s.disk)).prop; apply Subtype.ext; change s.f (‖_‖⁻¹ • k X') = x.val; rw [le_antisymm b a, inv_one, one_smul]; exact H _
 obtain ⟨F, v, t⟩ := glue_closed (U := V) (s.isClosed_disk.preimage continuous_subtype_val) (s.isClosed_exterior.preimage continuous_subtype_val) p y T W; exact ⟨F, fun x => t (⟨⟨x, s.exterior_subset_punctured x.prop⟩, x.prop⟩ : U)⟩

namespace Boundary
local notation "S" => (inclusion unitDisk) ⁻¹' sphere 0 1
private lemma mem_iff_norm_eq_one (x : ↥unitDisk) : x ∈ S ↔ ‖x.val‖ = 1 := mem_sphere_zero_iff_norm

private def radius : C(unitDisk, ℝ) := ⟨fun x => ‖x.val‖, by fun_prop⟩

def sphereDeformation : RadialPair S := by
 have h(x:expansionDomain radius):‖x.val.2 • x.val.1.val‖=x.val.2*radius x.val.1:= by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg]; rfl; exact zero_le_one.trans x.prop.1
 refine ⟨radius, fun x => mem_closedBall_zero_iff.mp x.prop, fun x => norm_nonneg x.val,
     Set.ext mem_iff_norm_eq_one, ⟨fun x => ⟨_, mem_closedBall_zero_iff.mpr
         ((h x).trans_le x.prop.2)⟩, by fun_prop⟩, fun x => Subtype.ext (one_smul ℝ _), h⟩

open HomotopyGroup.RadialPair

omit [T2Space X] in
lemma mem_exterior_iff (x : s.disk) : x.val ∈ s.exterior ↔ s.diskHomeomorph.symm x ∈ S := by
 obtain ⟨x, rfl⟩ := s.diskHomeomorph.surjective x; rw [Homeomorph.symm_apply_apply, s.diskHomeomorph_apply, s.mem_exterior, mem_iff_norm_eq_one]; exact ⟨fun t => le_antisymm (mem_closedBall_zero_iff.mp x.prop) t, fun t => t.ge⟩

def diskDeformation : RadialPair (Subspaces.restrictSet s.exterior s.disk) :=
  RadialPair.pull s.diskHomeomorph.symm sphereDeformation (Set.ext fun x => mem_exterior_iff s x)

end Boundary

variable {Z : Type*} [TopologicalSpace Z]

lemma extend_homotopy (T : C(X, Z)) (F : C(I×s.exterior, Z)) (p : ∀ x : s.exterior, F (0, x) =
      T x.val) :
    ∃ H : C(I × X, Z), (∀ x : X, H (0, x) = T x) ∧ ∀ i : I, ∀ x : s.exterior, H (i, x.val) =
      F (i, x) := by
 let A := Subspaces.restrictSet s.exterior s.disk; let f (x : I× A) := F (x.1, ⟨x.2.val.val, x.2.prop⟩); obtain ⟨g, b, k⟩ := (Boundary.diskDeformation s).extend_homotopy (T.comp (inclusion s.disk)) ⟨f, by unfold f; fun_prop⟩ (fun x => (p ⟨x.val.val, x.prop⟩).symm)
 let U : Set (I × X) := Prod.snd ⁻¹' s.disk; let V:Set (I ×X):= Prod.snd ⁻¹' s.exterior; let a (x:U) := g (x.val.1,⟨x.val.2,x.prop⟩); let u (x:V) := F (x.val.1,⟨x.val.2,x.prop⟩); have j : U∪V=Set.univ:= by rw [← preimage_union]; simp [s.disk_union_exterior]
 obtain ⟨H,c,v⟩:= glue_closed (s.isClosed_disk.preimage continuous_snd) (s.isClosed_exterior.preimage continuous_snd) j ⟨a,by unfold a; fun_prop⟩ ⟨u,by unfold u; fun_prop⟩ (fun x y h=> k (show I × A from (x.1,⟨⟨x.2,y⟩,h⟩))); refine ⟨H,?_, fun i x=> v (⟨(i,x.val),x.prop⟩:V)⟩; intro x; rcases (show x∈ s.disk∪ s.exterior from s.disk_union_exterior ▸ mem_univ _) with l|l; exact (c (⟨(0,x),l⟩:U)).trans (b _); exact (v (⟨(0,x),l⟩:V)).trans (p _)

variable (h : HasCharts X (3+1))
variable [CompactSpace X] [SecondCountableTopology X] [SimplyConnectedSpace X]
  [LocallyPathConnectedSpace X]
variable (t : ∀ i, i+1 ≠ 4→ Subsingleton (Homology ℤ X (i+1)))
include h t
theorem exterior_contracts (p : s.exterior) : Nonempty (Chains.Contraction p) := by
 have : CompactSpace (↥s.exterior) := isCompact_iff_compactSpace.mp s.isClosed_exterior.isCompact; obtain ⟨F, v⟩ := s.exists_retraction; let y := ContinuousMap.inclusion s.exterior_subset_punctured; have H(x : s.exterior) : F (y x) = x := v x; have k := (ContinuousMap.Homotopic.refl F).comp (s.nullhomotopic_punctured h t (y p) y); change ContinuousMap.Homotopic _ _; rwa [show F.comp y = .id _ from ContinuousMap.ext H, show F.comp (.const _ (y p)) = (.const _ p : C(s.exterior, s.exterior)) from ContinuousMap.ext (fun _ => H _)] at k

end EuclideanChart
end

end OAI.Topology.HomologySphere

/-! ## Collapsing the exterior of a chart disk -/

namespace OAI.Topology.HomologySphere

open Function Set Filter _root_.Topology TopologicalSpace SingularHomology SingularHomology.Chains
  HomotopyGroup Metric
open LocalHomology
open scoped unitInterval
noncomputable section
variable {X Z : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Z] [T2Space Z]
  [CompactSpace Z]
namespace EuclideanChart
variable (s : HomologySphere.EuclideanChart X) (z : Z) (H : (↥s.interior) ≃ₜ (↥(punctured z)))

include s z H in
omit [T2Space Z] in
private lemma exists_collapse_map :
    ∃ p : C(X, Z), (∀ x : s.interior, p x.val = (H x).val) ∧ (∀ x ∈ s.exterior, p x = z) := by
 classical
 let f(x : X) := if p : x ∈ s.interior then (H (⟨x, p⟩ : s.interior)).val else z; have h (x : s.interior) : f x.val = (H x).val := dite_eq_left x.prop; have k (x : X)(v : x ∈ s.exterior) : f x = z := dite_eq_right v; refine ⟨⟨f, ?_⟩, h, k⟩; apply continuous_def.mpr; intro S u; let p (x : s.interior) := f x.val; have w : Continuous p := Eq.mpr (congrArg Continuous (funext h)) (continuous_subtype_val.comp H.continuous); let a := s.isOpen_interior; by_cases v : z ∈ S; swap
 · let L := p ⁻¹' S; rw [show f ⁻¹' S = (inclusion s.interior) '' L from by
        ext x; constructor; intro t; by_cases b : x ∈ s.interior; exact ⟨⟨x, b⟩, t, rfl⟩; exact (v (k x b ▸ (show f x ∈ S from t))).elim; rintro ⟨x, h, rfl⟩; exact h]; exact a.isOpenMap_subtype_val L (u.preimage w)

 let L : Set (punctured z) := Subspaces.restrictSet Sᶜ (punctured z); let g : L→ X := fun x => (H.symm x.val).val; have t : IsCompact (Sᶜ : Set Z) := u.isClosed_compl.isCompact; let H0 : L≃ₜ (Sᶜ : Set Z) := Subspaces.restrictSetHomeomorph (fun x t => fun b => t ((show x = z from b) ▸ v)); let : CompactSpace (↥(Sᶜ : Set Z)) := isCompact_iff_compactSpace.mp t; let : CompactSpace L := H0.symm.compactSpace; have D : range g = f ⁻¹' Sᶜ := by
   ext x; constructor; rintro ⟨y, rfl⟩; change f (H.symm (y.val)).val ∈ Sᶜ; rw [h, Homeomorph.apply_symm_apply]; exact y.prop
   intro t; by_cases u : x ∈ s.interior; let F : s.interior := ⟨x, u⟩; refine ⟨(⟨H F, ?_⟩ : L), ?_⟩; exact (show (H F).val ∈ Sᶜ from (h F) ▸ (show f F.val ∈ Sᶜ from t)); unfold g; exact congrArg Subtype.val (H.symm_apply_apply _)
   exact (t (k x u ▸ v)).elim
 rw [← isClosed_compl_iff, ← preimage_compl, ← D]; exact (isCompact_range (f := g) (by unfold g; fun_prop)).isClosed
include H
omit [T2Space Z] in
private lemma exists_surjective_collapse :
    ∃ p : C(X, Z), Surjective p ∧ ∀ x y, p x = p y ↔ x = y ∨ x ∈ s.exterior ∧ y ∈ s.exterior := by
 obtain ⟨p, v, t⟩ := exists_collapse_map s z H; refine ⟨p, ?_, ?_⟩; intro x; by_cases e : x = z; obtain ⟨x', h⟩ := s.exterior_nonempty; exact ⟨x', (t x' h).trans e.symm⟩; exact ⟨(H.symm (⟨x, e⟩ : punctured z)).val, (v _).trans (congrArg Subtype.val (H.apply_symm_apply _))⟩
 intro x y; constructor; intro b; by_cases X : x ∈ s.interior; swap; by_cases Y : y ∈ s.interior; exact False.elim ((H ⟨y, Y⟩).prop ((v (⟨y, Y⟩ : s.interior)).symm.trans (b.symm.trans (t x X)))); exact Or.inr ⟨X, Y⟩
 by_cases Y : y ∈ s.interior; exact Or.inl (congrArg Subtype.val (H.injective (Subtype.ext ((v ⟨x, X⟩).symm.trans (b.trans (v ⟨y, Y⟩)))))); exact False.elim ((H ⟨x, X⟩).prop ((v ⟨x, X⟩).symm.trans (b.trans (t y Y))))
 intro t'; exact t'.elim (fun v => congrArg p v) (fun v => (t x v.1).trans (t y v.2).symm)

variable [CompactSpace X]

lemma homotopyEquiv_of_contractible_exterior (x : s.exterior) (p : Contraction x) :
    Nonempty (ContinuousMap.HomotopyEquiv X Z) := by
 obtain ⟨F, g, t⟩ := exists_surjective_collapse s z H; obtain ⟨m, p0, P⟩ := s.extend_homotopy (ContinuousMap.id X) ((inclusion s.exterior).comp p.toContinuousMap) (fun x => congrArg (fun x : s.exterior => x.val) (p.map_zero_left x));
 let W := IsQuotientMap.of_surjective_continuous g F.continuous; let f : C(I × X, I × Z) := ContinuousMap.prodMk .fst (F.comp .snd); have c : IsQuotientMap f := IsQuotientMap.of_surjective_continuous  (fun p => by obtain ⟨x, u⟩ := g p.2; exact ⟨(p.1, x), Prod.ext rfl u⟩) f.continuous
 have k (a : s.exterior) : m (1, a.val) = x.val := (P 1 a).trans (congrArg Subtype.val (p.map_one_left a)); let L := m.comp (ContinuousMap.prodMk (.const _ 1) (.id _))
 have u : FactorsThrough L F:= by intro x y a; rcases (t _ _).1 a with h|h; exact congrArg _ h; exact (k (⟨x,h.1⟩:s.exterior)).trans (k (⟨y,h.2⟩:s.exterior)).symm
 have U (i : I) (x : X) (h : x ∈ s.exterior) : m (i, x) ∈ s.exterior :=
   P i ⟨x, h⟩ ▸ (p (i, ⟨x, h⟩)).prop
 have D : FactorsThrough (F.comp m) f := by
   rintro ⟨i,x⟩ ⟨j,y⟩ b; obtain rfl:i=j:=congrArg Prod.fst b; rcases (t x y).1 (congrArg Prod.snd b) with t|h; subst y; rfl; exact (t _ _).2 (Or.inr ⟨U i _ h.1,U i _ h.2⟩)
 let Y := W.lift L u; let M := c.lift (F.comp m) D; have v (x : X) : Y (F x) = m (1, x) := DFunLike.congr_fun (W.lift_comp L u) x; have a(i : I)(x : X) : M (i, F x) = F (m (i, x)) := DFunLike.congr_fun (c.lift_comp (F.comp m) D) (i, x)
 have k : Nonempty ((ContinuousMap.id X).Homotopy (Y.comp F)) := ⟨m, p0, fun x => (v x).symm⟩; refine ⟨⟨F, Y, ContinuousMap.Homotopic.symm k, ContinuousMap.Homotopic.symm ?_⟩⟩; refine ⟨M, ?_, ?_⟩; intro z; obtain ⟨x, rfl⟩ := g z; exact (a 0 x).trans (congrArg F (p0 x)); intro z; obtain ⟨x, rfl⟩ := g z; exact (a 1 x).trans (congrArg F (v x).symm)

open SphereModel

omit H [CompactSpace X] in
omit [T2Space X] in
private theorem interior_equiv_punctured_sphere :
    ∃ x : SphereModel.Sphere4, Nonempty ((↥s.interior) ≃ₜ (↥(punctured x))) := by
 let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4+1) := ⟨by simp⟩; obtain ⟨p, w⟩ := (NormedSpace.sphere_nonempty.mpr zero_le_one : (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1).Nonempty)
 let x : Sphere4 := ⟨p, w⟩; let f := stereographic' 4 x; let e : (↥(punctured x))≃ₜ Space4 := ((Homeomorph.setCongr (by rw [show f.source = {x}ᶜ from stereographic'_source ..])).trans f.toHomeomorphSourceTarget).trans ((Homeomorph.setCongr (show f.target = univ from stereographic'_target ..)).trans (Homeomorph.Set.univ _))
 let g : Model4≃ₜ Space4 := (ContinuousLinearEquiv.ofFinrankEq (show Module.finrank ℝ Model4 = Module.finrank ℝ SphereModel.Space4 from by simp [Model4, SphereModel.Space4, Module.finrank_prod]) : Model4≃L[ℝ] SphereModel.Space4).toHomeomorph; exact ⟨x, ⟨(s.openEmbedding.isEmbedding.homeomorphImage unitBall).symm.trans (Homeomorph.unitBall.symm.trans (g.trans e.symm))⟩⟩

omit H
variable [SecondCountableTopology X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
variable (h : HasCharts X (3+1)) (k : ∀ i, i+1 ≠ 4→ Subsingleton (Homology ℤ X (i+1)))
include h k

lemma nonempty_homotopyEquiv_sphere :
    Nonempty (ContinuousMap.HomotopyEquiv X SphereModel.Sphere4) := by
 let b : HomologySphere.EuclideanChart X := (EuclideanChart.exists_chart h).some; obtain ⟨z, x⟩ := b.interior_equiv_punctured_sphere; obtain ⟨y, v⟩ := b.exterior_nonempty; let p : b.exterior := ⟨y, v⟩; exact homotopyEquiv_of_contractible_exterior b z x.some p (b.exterior_contracts h k p).some

end EuclideanChart
end

end OAI.Topology.HomologySphere
