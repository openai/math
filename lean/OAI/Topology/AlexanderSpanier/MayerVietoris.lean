import Mathlib.Analysis.Normed.Module.Connected
import OAI.Topology.AlexanderSpanier.Cohomology

/-!
The restriction sequence for two compact sets bounds the cohomology of their union and gives
relations among their Betti numbers.
-/

namespace OAI.Topology.AlexanderSpanier

noncomputable section

open Function Set _root_.Topology TopologicalSpace Filter
open Module (finrank)
open scoped Classical

namespace Complex

def prod (A B : Complex ℚ) : Complex ℚ where
 M i := ModuleCat.of ℚ (A.M i × B.M i)
 d i := (A.d i).prodMap (B.d i)
 d_comp_d i _ := Prod.ext (A.d_comp_d i _) (B.d_comp_d i _)

namespace prod
variable {A B : Complex ℚ}

def fst : (prod A B).Map A where
 component _ := LinearMap.fst ℚ _ _
 commutes _ _ := rfl

def snd : (prod A B).Map B where
 component _ := LinearMap.snd ℚ _ _
 commutes _ _ := rfl

def join {D : Complex ℚ} (f : D.Map A) (g : D.Map B) : D.Map (prod A B) where
 component i := (f.component i).prod (g.component i)
 commutes n x := Prod.ext (f.commutes n x) (g.commutes n x)

variable (A B)

def cohomologyEquiv (i) : (prod A B).H i ≃ₗ[ℚ] (A.H i × B.H i) :=
 .ofBijective ((fst.onH i).prod ((snd (B := B)).onH i)) (by
   constructor
   · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
     intro x e
     obtain ⟨u, rfl⟩ : ∃u, (prod A B).cls i u = x := (prod A B).cls_surjective i x
     have a := A.cls_eq_zero.mp (congrArg Prod.fst e)
     have b := B.cls_eq_zero.mp (congrArg Prod.snd e)
     apply (prod A B).cls_eq_zero.mpr
     cases i
     · exact Prod.ext a b
     obtain ⟨x, f⟩ := a; obtain ⟨y, g⟩ := b
     exact ⟨(x, y), Prod.ext f g⟩
   rintro ⟨x, y⟩
   obtain ⟨u, rfl⟩ := A.cls_surjective i x
   obtain ⟨v, rfl⟩ := B.cls_surjective i y
   exact ⟨(prod A B).cls i ⟨(u.val, v.val), Prod.ext u.prop v.prop⟩, rfl⟩)

end prod

structure FiniteBelow (A : Complex ℚ) (n : ℕ) : Prop where
 finiteCohomology : A.FiniteCohomology
 bounded (i : ℕ) (h : n ≤ i) : Subsingleton (A.H i)

variable {A B : Complex ℚ} {n m : ℕ}

lemma FiniteBelow.of_injective (h : B.FiniteBelow n) (f : ∀i, A.H i→ₗ[ℚ] B.H i)
    (e : ∀i, Injective (f i)) :
    A.FiniteBelow n where
 finiteCohomology := h.finiteCohomology.of_injective _ e
 bounded i hi := have := h.bounded i hi;(e _).subsingleton

lemma FiniteBelow.of_equiv (h : A.FiniteBelow n) (e : ∀i, A.H i ≃ₗ[ℚ] B.H i) : B.FiniteBelow n :=
 h.of_injective (fun i => (e i).symm.toLinearMap) (fun i => (e i).symm.injective)

lemma FiniteBelow.mono (h : A.FiniteBelow n) (e : n ≤ m) : A.FiniteBelow m :=
  ⟨h.finiteCohomology, fun _ hm => h.bounded _ (e.trans hm)⟩

lemma finiteBelow_prod : (A.prod B).FiniteBelow n ↔ A.FiniteBelow n ∧ B.FiniteBelow n := by
 let e := prod.cohomologyEquiv A B
 constructor
 · intro h
   constructor
   · exact h.of_injective (fun i => (e i).symm.toLinearMap ∘ₗ LinearMap.inl ..) (fun i =>
       ((e i).symm.injective.comp (fun _ _ z => congrArg Prod.fst z)))
   exact h.of_injective (fun i => (e i).symm.toLinearMap ∘ₗ LinearMap.inr ..) (fun i =>
       ((e i).symm.injective.comp (fun _ _ z => congrArg Prod.snd z)))
 rintro ⟨l, r⟩
 have d (i) (hi : n ≤ i) : Subsingleton ((A.prod B).H i) :=
   haveI := l.bounded _ hi; haveI := r.bounded _ hi; (e i).injective.subsingleton
 exact ⟨⟨fun i =>
    haveI := l.finiteCohomology.finiteDimensional i; haveI := r.finiteCohomology.finiteDimensional i
    FiniteDimensional.of_injective (e i).toLinearMap (e i).injective, n, d⟩, d⟩

open SurjectiveMap
variable (f : A.Map B) (s : ∀i, Surjective (f.component i))
include s

lemma finiteBelow_kernel (a : A.FiniteBelow (n+1)) (b : B.FiniteBelow n) :
    (kernelComplex f).FiniteBelow (n+1) where
 finiteCohomology := finiteCohomology_kernel _ s a.finiteCohomology b.finiteCohomology
 bounded i hi := by
   cases i
   · omega
   rename_i i
   have ex := exact_delta _ s i
   have := b.bounded i (by omega)
   have := a.bounded _ hi
   have : Surjective (delta f s i) := fun u => (ex _).mp (Subsingleton.elim ..)
   exact this.subsingleton

lemma finiteBelow_of_exact (l : (kernelComplex f).FiniteBelow n) (b : B.FiniteBelow n) :
    A.FiniteBelow n where
 finiteCohomology := finiteCohomology_domain _ s l.finiteCohomology b.finiteCohomology
 bounded i hi :=
   haveI := l.bounded _ hi
   haveI := b.bounded _ hi
   have t : Surjective ((inclusion f).onH i) :=
     fun _ => (exact_inclusion _ s i _).mp (Subsingleton.elim ..)
   t.subsingleton

lemma h0_add (l : A.FiniteCohomology) (surzero : Surjective (f.onH 0)) :
    finrank ℚ (A.H 0) = finrank ℚ ((kernelComplex f).H 0)+finrank ℚ (B.H 0) := by
 have := l.finiteDimensional 0
 have e := (f.onH 0).finrank_range_add_finrank_ker
 rw [(exact_inclusion _ s 0).linearMap_ker_eq, LinearMap.range_eq_top.mpr surzero,
   LinearMap.finrank_range_of_inj (inclusion_injective_zero _), finrank_top] at e
 omega

end Complex

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def betti (X : Type) [TopologicalSpace X] (i : ℕ) := finrank ℚ ((absolute ℚ X).H i)

abbrev b0 (X : Type) [TopologicalSpace X] := betti X 0

abbrev FiniteBelow (X : Type) [TopologicalSpace X] := Complex.FiniteBelow (absolute ℚ X)

lemma betti_homeomorph (e : X≃ₜY) (i : ℕ) : betti X i = betti Y i :=
  (homeomorphEquiv (R := ℚ) e i).finrank_eq

lemma finiteBelow_homeomorph {i : ℕ} (e : X≃ₜY) (s : FiniteBelow X i) : FiniteBelow Y i :=
  s.of_equiv (homeomorphEquiv e)

lemma euler_eq_betti_sub (h : FiniteBelow X 2) : χ X = (b0 X : ℤ) - betti X 1 := by
 unfold χ
 rw [Complex.euler_eq _ 2 h.bounded]
 simp [Complex.partialSum, Finset.sum_range_succ, b0, betti, sub_eq_add_neg]

lemma finiteBelow_empty [IsEmpty X] : FiniteBelow X 0 := ⟨hasEuler_empty.1, fun i _ =>
   haveI := subsingleton_germ_empty ℚ (Set.univ : Set X) (n := i) (by simp; infer_instance)
   ((absolute ℚ X).cls_surjective i).subsingleton⟩

lemma b0_empty (X : Type) [TopologicalSpace X] [IsEmpty X] : b0 X = 0 :=
  haveI := (finiteBelow_empty (X := X)).bounded _ le_rfl; Module.finrank_zero_of_subsingleton

lemma finiteBelow_unit : FiniteBelow Unit 1 := by
 refine ⟨hasEuler_contractible.1, ?_⟩
 intro i hi
 cases i
 · omega
 rename_i n
 let T := absolute ℚ Unit
 have z (x : T.H (n+1)) : x = 0 := by
   obtain ⟨y, rfl⟩ := T.cls_surjective _ x
   obtain ⟨p, hp⟩ := germ_surjective univ ℚ _ y.val
   apply T.cls_eq_zero.mpr
   have h := (germ_Z univ).mp (hp.symm ▸ y.prop)
   obtain ⟨U, s, c⟩ := h () trivial
   have d : TupleCochain.diff (n+2) p = 0 := funext fun v => c v (fun _ => mem_of_mem_nhds s)
   have u := TupleCochain.diff_cons _ () p
   rw [d, TupleCochain.first_zero, eq_comm, sub_eq_zero] at u
   exact ⟨germ univ _ (TupleCochain.first () p), (germ_d ..).trans ((congrArg _ u.symm).trans hp)⟩
 exact ⟨fun a b => (z a).trans (z b).symm⟩

lemma finiteBelow_contractible [CompactSpace X] [ContractibleSpace X] : FiniteBelow X 1 := by
 obtain ⟨x, ⟨h⟩⟩ := id_nullhomotopic X
 let f : X→Unit := fun _ => ()
 let r : Unit→X := fun _ => x
 refine finiteBelow_unit.of_injective ((pullback (R := ℚ) r continuous_const).onH) ?_
 intro i; apply LeftInverse.injective (g := (pullback (R := ℚ) f continuous_const).onH i)
 intro v; rw [pullback_comp]
 exact (DFunLike.congr_fun (pullback_eq_of_homotopy h i) v).symm.trans (pullback_id ..)

lemma euler_eq_betti_zero (h : FiniteBelow X 1) : χ X = (b0 X : ℤ) := by
 unfold χ; rw [Complex.euler_eq _ 1 h.bounded]
 simp [Complex.partialSum, betti, b0]

lemma b0_unit : b0 Unit = 1 := by
 have t := (euler_eq_betti_zero finiteBelow_unit).symm.trans hasEuler_contractible.2
 omega

lemma b0_pos (r : FiniteCohomology X) (x : X) : 1 ≤ b0 X := by
 rw [← b0_unit]
 let f : Unit→X := fun _ => x
 let g : X→Unit := fun _ => ()
 have w := injective_of_retraction (R := ℚ) f g continuous_const continuous_const (fun _ => rfl) 0
 have := r.finiteDimensional 0
 exact LinearMap.finrank_le_finrank_of_injective w

lemma b0_of_constant_bool (x : X) (e : ∀u : X→Bool, Continuous u → ∀y, u y = u x)
    (r : FiniteCohomology X) :
    b0 X = 1 := by
 refine le_antisymm ?_ (b0_pos r x)
 rw [← b0_unit]
 have := finiteBelow_unit.finiteCohomology.finiteDimensional 0
 apply LinearMap.finrank_le_finrank_of_injective (f :=
     (pullback (R := ℚ) (fun (_ : Unit) => x) continuous_const).onH 0)
 rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
 intro v hv
 let C := absolute ℚ X
 obtain ⟨z, rfl⟩ := C.cls_surjective 0 v
 obtain ⟨p, hp⟩ := germ_surjective univ ℚ _ z.val
 -- p locally constant.
 have l : ∀a, ∀ᶠ y in 𝓝 a, p (fun _ => y) = p (fun _ => a) := by
    intro a
    obtain ⟨U, hU, b⟩ := (germ_Z univ).mp (hp.symm ▸ z.prop) a trivial
    filter_upwards [hU] with y hy
    have t := b (Fin.cons a (fun (_ : Fin 1) => y)) (by intro i; cases i using Fin.cases <;> simp [hy, mem_of_mem_nhds hU])
    replace t := sub_eq_zero.mp t
    simp at t
    unfold TupleCochain.diff TupleCochain.first at t
    exact t.trans (congrArg p (funext (by intro i; fin_cases i;rfl)))
 have pv := (absolute ℚ Unit).cls_eq_zero.mp hv
 rw [Complex.mem_B_zero, Complex.Map.onZ_val, ← hp, pullback, germPullback_germ, germ_zero] at pv
 obtain ⟨U, h, f⟩ := pv () trivial
 have h0 : p (fun _ => x) = 0 := f default (fun _ => mem_of_mem_nhds h)
 apply C.cls_eq_zero.mpr
 rw [C.mem_B_zero, ← hp, germ_zero]
 intro a _
 refine ⟨Set.univ, univ_mem, fun y _ => ?_⟩
 let g b := decide (p (fun _ => b) = 0)
 have c : IsLocallyConstant g := (IsLocallyConstant.iff_eventually_eq _).mpr fun b =>
    (l b).mono (fun z m => by simp [g, m])
 have t := e _ c.continuous (y 0)
 simp [g, h0] at t
 exact (congrArg p (funext (by intro i; fin_cases i;rfl))).trans t

end

end OAI.Topology.AlexanderSpanier

namespace OAI.Topology.AlexanderSpanier

noncomputable section

open Function Set _root_.Topology TopologicalSpace Filter
open Module (finrank)
open scoped Classical

variable {X : Type} [TopologicalSpace X] {A B : Set X}

def restrict (e : A ⊆ B) : (germComplex ℚ B).Map (germComplex ℚ A) :=
 germPullback ℚ id e (fun _ _ => continuousAt_id)

open _root_.OAI.Topology.AlexanderSpanier.Complex
variable (A B)

abbrev unionCover (A B : Set X) := (germComplex ℚ A).prod (germComplex ℚ B)

def difference : (unionCover A B).Map (germComplex ℚ (A∩B)) := by

  let p : Map (unionCover A B) (germComplex ℚ (A∩B)) := prod.fst.comp (restrict inter_subset_left)
  let q : Map (unionCover A B) (germComplex ℚ (A∩B)) := prod.snd.comp (restrict inter_subset_right)
  exact ⟨p.component-q.component, by intro n v; simp [p.commutes, q.commutes]⟩

lemma difference_germ (n p q) :
   (difference A B).component n (germ A n p, germ B n q) = germ (A∩B) n (p-q) :=
     (map_sub (germ (A∩B) n) p q).symm

lemma difference_surjective (n) : Surjective ((difference A B).component n) := by
 intro x; obtain ⟨p, rfl⟩ := germ_surjective _ ℚ n x
 exact ⟨(germ A n p, germ B n 0), by rw [difference_germ, sub_zero]⟩

def restrictPair : Map (germComplex ℚ (A∪B)) (unionCover A B) := prod.join
   (restrict subset_union_left) (restrict subset_union_right)

def toDifferenceKernel :
    Map (germComplex ℚ (A∪B)) (SurjectiveMap.kernelComplex (difference A B)) where
 component i := ((restrictPair A B).component i).codRestrict _ (by
   intro x; obtain ⟨p, rfl⟩ := germ_surjective _ ℚ i x
   rw [LinearMap.mem_ker]
   exact (difference_germ ..).trans (by rw [sub_self,map_zero]))
 commutes _ _ := Subtype.ext ((restrictPair ..).commutes _ _)

variable {A B} [MetrizableSpace X]

lemma exists_separating_set (a : IsClosed A) (b : IsClosed B) :
 ∃ S : Set X, (∀x ∈ A \ B, S∈𝓝 x) ∧ (∀x ∈ B \ A, Sᶜ∈𝓝 x) := by
 let := metrizableSpaceMetric X
 rcases A.eq_empty_or_nonempty with rfl|ea
 · exact ⟨∅, by simp⟩
 rcases B.eq_empty_or_nonempty with rfl|eb
 · exact ⟨univ, by simp⟩
 refine ⟨{x|Metric.infDist x A<Metric.infDist x B},fun x hx=> (isOpen_lt (Metric.continuous_infDist_pt A) (Metric.continuous_infDist_pt B)).mem_nhds ?_,?_⟩
 · (rw [Set.mem_ofPred_eq, Metric.infDist_zero_of_mem hx.1, b.notMem_iff_infDist_pos eb |>.symm]; exact hx.2)
 intro x hx
 refine mem_of_superset ((isOpen_lt (Metric.continuous_infDist_pt B)
       (Metric.continuous_infDist_pt A)).mem_nhds  ?_) (fun y (he : Metric.infDist y B <
       Metric.infDist y A) => not_lt_of_gt he)
 (rw [Set.mem_ofPred_eq, Metric.infDist_zero_of_mem hx.1, ← a.notMem_iff_infDist_pos ea]; exact hx.2)

lemma toDifferenceKernel_bijective (a : IsClosed A) (b : IsClosed B) (n) :
    Bijective ((toDifferenceKernel A B).component n) := by
  constructor
  · intro x y d
    obtain ⟨p, rfl⟩ := germ_surjective _ ℚ n x; obtain ⟨q, rfl⟩ := germ_surjective _ ℚ n y
    have e :=
      (germ_eq (R := ℚ) A (n := n) (p := p) (q := q)).mp (congrArg Prod.fst
          (congrArg Subtype.val d))
    have f :=
      (germ_eq (R := ℚ) B (n := n) (p := p) (q := q)).mp (congrArg Prod.snd
          (congrArg Subtype.val d))
    exact (germ_eq _).mpr (fun x h => h.elim (e x) (f x))
  rintro ⟨⟨x, y⟩, t⟩
  obtain ⟨p, rfl⟩ := germ_surjective _ ℚ n x; obtain ⟨q, rfl⟩ := germ_surjective _ ℚ n y
  erw [LinearMap.mem_ker, difference_germ, germ_zero] at t
  obtain ⟨S, W, L⟩ := exists_separating_set a b
  let g : TupleCochain ℚ X (n+1) := fun v => if v 0 ∈ S then p v else q v
  refine ⟨germ _ _ g, Subtype.ext (Prod.ext ((germ_eq A).mpr ?_) ((germ_eq B).mpr ?_))⟩
  · intro x hx; by_cases s : x ∈ B
    · obtain ⟨U, hU, z⟩ := t x ⟨hx, s⟩
      refine ⟨U, hU, fun v hv => sub_eq_zero.mpr ?_⟩
      change g v = p v
      simp [g, show p v = q v from sub_eq_zero.mp (z v hv)]
    exact ⟨_, W x ⟨hx, s⟩, fun v hv => sub_eq_zero.mpr (ite_eq_left (hv 0))⟩
  intro x hx; by_cases s : x ∈ A
  · obtain ⟨U, hU, z⟩ := t x ⟨s, hx⟩
    refine ⟨U, hU, fun v hv => sub_eq_zero.mpr ?_⟩
    change g v = q v
    simp [g, show p v = q v from sub_eq_zero.mp (z v hv)]
  exact ⟨_, L x ⟨hx, s⟩, fun v hv => sub_eq_zero.mpr (ite_eq_right (hv 0))⟩

private def mayerVietorisEquiv (a : IsCompact A) (b : IsCompact B) (i) :
  (SurjectiveMap.kernelComplex (difference A B)).H i ≃ₗ[ℚ] (absolute ℚ ↑(A∪B : Set X)).H i :=
 (LinearEquiv.ofBijective _ ((toDifferenceKernel A B).bijective_onH
       (toDifferenceKernel_bijective a.isClosed b.isClosed) i)).symm.trans
    (restrictionEquiv ℚ _ (a.union b) i)

lemma finiteBelow_union (a : IsCompact A) (b : IsCompact B) {n}
   (u : AlexanderSpanier.FiniteBelow A (n+1)) (v : AlexanderSpanier.FiniteBelow B (n+1))
     (w : AlexanderSpanier.FiniteBelow ↑(A∩B : Set X) n) :
    AlexanderSpanier.FiniteBelow ↑(A∪B : Set X) (n+1) :=
 let la := u.of_equiv (fun i => (restrictionEquiv _ _ a i).symm)
 let lb := v.of_equiv (fun i => (restrictionEquiv _ _ b i).symm)
 (finiteBelow_kernel _ (difference_surjective _ _) (finiteBelow_prod.mpr ⟨la, lb⟩) (w.of_equiv
    (fun i => (restrictionEquiv _ _ (a.inter b) i).symm))).of_equiv (mayerVietorisEquiv a b)

lemma finiteBelow_of_union (a : IsCompact A) (b : IsCompact B) {n}
   (j : AlexanderSpanier.FiniteBelow ↑(A∪B : Set X) n) (w : AlexanderSpanier.FiniteBelow ↑(A∩B :
         Set X) n) :
   AlexanderSpanier.FiniteBelow A n ∧ AlexanderSpanier.FiniteBelow B n := by
 obtain ⟨x, y⟩ := finiteBelow_prod.mp (finiteBelow_of_exact _ (difference_surjective _ _)
   (j.of_equiv (fun i => (mayerVietorisEquiv a b i).symm))
   (w.of_equiv (fun i => (restrictionEquiv _ _ (a.inter b) i).symm)))
 exact ⟨x.of_equiv (restrictionEquiv ℚ _ a), y.of_equiv (restrictionEquiv ℚ _ b)⟩

private lemma b0_add_of_surjective (a : IsCompact A) (b : IsCompact B)
   {n} (l : (unionCover A B).FiniteBelow n) (e : Surjective ((difference A B).onH 0)) :
    b0 A + b0 B = b0 ↑(A∪B : Set X) + b0 ↑(A∩B : Set X) := by
 obtain ⟨x, y⟩ := finiteBelow_prod.mp l
 have := x.finiteCohomology.finiteDimensional 0
 have := y.finiteCohomology.finiteDimensional 0
 have t := h0_add _ (difference_surjective _ _) l.finiteCohomology e
 rw [(mayerVietorisEquiv a b 0).finrank_eq, (restrictionEquiv ℚ _ (a.inter b) 0).finrank_eq,
   (prod.cohomologyEquiv ..).finrank_eq, Module.finrank_prod, (restrictionEquiv ℚ _ a 0).finrank_eq, (restrictionEquiv ℚ _ b 0).finrank_eq] at t
 exact t

lemma b0_add_of_finiteBelow {n} (a : IsCompact A) (b : IsCompact B)
    (u : AlexanderSpanier.FiniteBelow (A∪B : Set X) 1)
   (r : AlexanderSpanier.FiniteBelow (A∩B : Set X) n) :
   b0 A + b0 B = b0 ↑(A∪B : Set X) + b0 ↑(A∩B : Set X) := by
 let i := u.of_equiv (fun i => (mayerVietorisEquiv a b i).symm)
 let d := r.of_equiv (fun i => (restrictionEquiv _ _ (a.inter b) i).symm)
 have p :=
   finiteBelow_of_exact _ (difference_surjective _ _) (i.mono (Nat.le_add_left 1 n))
     (d.mono (Nat.le_succ n))

 have := i.bounded _ le_rfl
 exact b0_add_of_surjective a b p (fun _ => (SurjectiveMap.exact_map (difference A B) (difference_surjective A B) 0 _).mp (haveI : Subsingleton ((SurjectiveMap.kernelComplex (difference A B)).H 1) := i.bounded _ le_rfl; show (_ : (SurjectiveMap.kernelComplex (difference A B)).H 1) = _ from Subsingleton.elim ..))

omit [MetrizableSpace X] in
lemma finiteBelow_inter_of_disjoint {n} (d : Disjoint A B) :
    AlexanderSpanier.FiniteBelow (A∩B : Set X) n := by
 rw [d.inter_eq]; exact finiteBelow_empty.mono (Nat.zero_le _)

lemma b0_disjoint {n} (a : IsCompact A) (b : IsCompact B)
   (j : AlexanderSpanier.FiniteBelow (A∪B : Set X) n) (s : Disjoint A B) :
   b0 (A∪B : Set X) = b0 A+b0 B := by
 let i := j.of_equiv (fun i => (mayerVietorisEquiv a b i).symm)
 let d :=
   (finiteBelow_inter_of_disjoint (n := 0) s).of_equiv
     (fun i => (restrictionEquiv _ _ (a.inter b) i).symm)
 have p := finiteBelow_of_exact _ (difference_surjective _ _) i (d.mono (Nat.zero_le _))
 have := d.bounded _ le_rfl
 have e := b0_add_of_surjective a b p (fun _ => ⟨0, Subsingleton.elim ..⟩)
 rwa [s.inter_eq, b0_empty (∅:Set X), add_zero, eq_comm] at e

end

end OAI.Topology.AlexanderSpanier

namespace OAI.Topology.AlexanderSpanier

noncomputable section

open Function Set _root_.Topology TopologicalSpace Filter
open Module (finrank)
open scoped Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

structure EulerBound (K : Set X) (n : ℕ) (m : ℤ) : Prop where
 compact : IsCompact K
 finiteBelow : FiniteBelow K n
 euler_eq : χ K = m

namespace EulerBound
variable {K L : Set X} {n m : ℕ} {s t u : ℤ}

lemma weaken (h : EulerBound K n s) (e : n ≤ m) : EulerBound K m s :=
  ⟨h.compact, h.finiteBelow.mono e, h.euler_eq⟩

lemma image [T2Space Y] {f : X→Y} (h : EulerBound K n s) (a : ContinuousOn f K) (j : InjOn f K) :
    EulerBound (f '' K) n s := by
 have := isCompact_iff_compactSpace.mp h.compact
 let e := (a.domRestrict.isClosedEmbedding j.injective).isEmbedding
 let r := e.toHomeomorph.trans (Homeomorph.setCongr (show range (K.domRestrict f) = f '' K by ext; simp [Set.image]))
 exact ⟨h.compact.image_of_continuousOn a, finiteBelow_homeomorph r h.finiteBelow,
     (hasEuler_homeomorph r ⟨h.finiteBelow.finiteCohomology, h.euler_eq⟩).2⟩

lemma empty : EulerBound (∅:Set X) n 0 :=
  ⟨isCompact_empty, finiteBelow_empty.mono (Nat.zero_le _), hasEuler_empty.2⟩

lemma singleton (x : X) : EulerBound {x} 1 1 :=
  ⟨isCompact_singleton, finiteBelow_contractible, hasEuler_contractible.2⟩

lemma convex {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E]
    {K : Set E} (a : IsCompact K) (e : Convex ℝ K) (z : K.Nonempty) :
    EulerBound K 1 1 := haveI := isCompact_iff_compactSpace.mp a; haveI := e.contractibleSpace z
       ⟨a, finiteBelow_contractible, hasEuler_contractible.2⟩

variable [MetrizableSpace X]

lemma union (a : EulerBound K (n+1) s) (e : EulerBound L (n+1) t) (r : EulerBound (K∩L) n u) :
   EulerBound (K∪L) (n+1) (s+t-u) :=
 ⟨a.compact.union e.compact, finiteBelow_union a.compact e.compact a.finiteBelow e.finiteBelow
     r.finiteBelow,
  (hasEuler_union a.compact e.compact ⟨a.finiteBelow.finiteCohomology, a.euler_eq⟩ ⟨e.finiteBelow.finiteCohomology, e.euler_eq⟩ ⟨r.finiteBelow.finiteCohomology, r.euler_eq⟩).2⟩

lemma disjoint_union (a : EulerBound K (n+1) s) (e : EulerBound L (n+1) t) (d : Disjoint K L) :
   EulerBound (K∪L) (n+1) (s+t) := sub_zero (s+t) ▸ a.union e
     (show EulerBound (K∩L) n 0 from d.inter_eq.symm ▸ empty)

lemma finiteSet (f : K.Finite) : EulerBound K 1 K.ncard := by
 induction K, f using Set.Finite.induction_on with
 | empty => rw [ncard_empty]; norm_cast; exact empty
 | @insert x K e h ih =>
   rw [ncard_insert_of_notMem e h, Nat.cast_add, Nat.cast_one, add_comm, Set.insert_eq]
   exact (singleton _).disjoint_union ih (disjoint_singleton_left.mpr e)

end EulerBound

-- Generic splitting principle.
lemma induction_on_clopen {P : Set X→Prop} [MetrizableSpace X] {n}
   (empty : P ∅) (small : ∀K : Set X, IsCompact K → FiniteBelow K n → ∀x : K,
     (∀f : K→Bool, Continuous f → ∀y, f y = f x) → b0 K = 1→ P K)
   (both : ∀A B : Set X, IsCompact A → IsCompact B → FiniteBelow A n → FiniteBelow B n →
      Disjoint A B → P A→P B→P (A∪B)) :
   ∀K, IsCompact K→FiniteBelow K n→ P K := by
 suffices h :
     ∀b : ℕ, ∀K, IsCompact K→FiniteBelow K n→ b0 K ≤ b→ P K from fun K t c => h _ _ t c le_rfl
 intro b
 induction b using Nat.strong_induction_on with
 | h b ih =>
   intro K t c l
   rcases K.eq_empty_or_nonempty with rfl|⟨x,hx⟩
   · exact empty
   let a : K := ⟨x, hx⟩
   by_cases e : ∀g : K→Bool, Continuous g → ∀y, g y = g a
   · exact small _ t c a e (b0_of_constant_bool a e c.finiteCohomology)
   push Not at e
   obtain ⟨g, m, y, d⟩ := e
   let f := Subtype.val (p := (·∈K))
   let A := f '' (g ⁻¹' {g a})
   let B := f '' (g ⁻¹' {g a})ᶜ
   have r : A∪B = K := by
     dsimp [A, B, f]
     rw [← image_union, union_compl_self, image_univ, Subtype.range_coe_subtype];rfl
   have := isCompact_iff_compactSpace.mp t
   have s : IsCompact A := ((isClosed_singleton.preimage m).isCompact).image continuous_subtype_val
   have u : IsCompact B :=
     (((isOpen_discrete _).preimage m).isClosed_compl.isCompact).image continuous_subtype_val
   have gdis:Disjoint A B:=by simp [A,B,disjoint_iff_inter_eq_empty,f]
   replace c : FiniteBelow (A∪B : Set X) n := r.symm ▸ c
   obtain ⟨q, w⟩ := finiteBelow_of_union s u c (finiteBelow_inter_of_disjoint gdis)
   have z := b0_disjoint s u c gdis; rw [r] at z
   have z₁ := b0_pos q.finiteCohomology ⟨x, a, rfl, rfl⟩
   have z₂ := b0_pos w.finiteCohomology ⟨f y, y, d, rfl⟩
   rw [← r]
   exact both _ _ s u q w gdis (ih (b0 A) (by omega) A s q le_rfl)
      (ih (b0 B) (by omega) B u w le_rfl)

abbrev BoolMap (K : Set X) := C(↑K, Bool)

namespace BoolMap
variable {K L : Set X}

def ofContinuousOn (f : X→Bool) (e : ContinuousOn f K) : BoolMap K := ⟨_, e.domRestrict⟩

def extend (g : BoolMap K) (x : X) : Bool := if h : x ∈ K then g ⟨x, h⟩ else false

lemma extend_apply (g : BoolMap K) {x : X} (e : x ∈ K) : extend g x = g ⟨x, e⟩ := dite_eq_left e

lemma continuousOn_extend (g : BoolMap K) : ContinuousOn (extend g) K := by
 rw [continuousOn_iff_continuous_domRestrict]
 exact g.continuous.congr (fun x => (extend_apply _ x.prop).symm)

def restrict (g : BoolMap K) (e : L ⊆ K) : BoolMap L :=
  ofContinuousOn _ ((continuousOn_extend g).mono e)

lemma card_disjoint_union (e : IsCompact K) (m : IsCompact L) [T2Space X] (d : Disjoint K L) :
   Nat.card (BoolMap (K∪L)) = Nat.card (BoolMap K)*Nat.card (BoolMap L) := by
 rw [← Nat.card_prod]
 apply Nat.card_congr
 apply Equiv.ofBijective (fun g => (BoolMap.restrict g subset_union_left,
       BoolMap.restrict g subset_union_right))
 constructor
 · intro f g r
   ext ⟨x, h⟩
   rw [← extend_apply, ← extend_apply]
   rcases h with s|s
   · exact congrArg (fun a : BoolMap K => a ⟨x, s⟩) (congrArg Prod.fst r)
   exact congrArg (fun a : BoolMap L => a ⟨x, s⟩) (congrArg Prod.snd r)
 rintro ⟨f, g⟩
 let h := K.piecewise (extend f) (extend g)
 have left : EqOn h (extend f) K := fun _ v => ite_eq_left v
 have right : EqOn h (extend g) L := fun _ v => ite_eq_right (disjoint_left.mp d.symm v)
 have t : ContinuousOn h (K∪L) := ((continuousOn_extend f).congr left).union_of_isClosed
    ((continuousOn_extend g).congr right) e.isClosed m.isClosed
 refine ⟨ofContinuousOn h t, Prod.ext (ContinuousMap.ext fun ⟨x, u⟩ => ?_)
     (ContinuousMap.ext fun ⟨x, u⟩ => ?_)⟩
 · exact (extend_apply (x := x) (ofContinuousOn h t) (Or.inl u)).trans
     ((left u).trans (extend_apply _ u))
 exact (extend_apply (x := x) (ofContinuousOn h t) (Or.inr u)).trans
   ((right u).trans (extend_apply _ u))

lemma card [MetrizableSpace X] {n} (t : IsCompact K) (e : FiniteBelow K n) :
   Nat.card (BoolMap K) = 2^b0 K := by
 replace e₂ := e.mono (m := n+1) (Nat.le_succ _)
 refine induction_on_clopen (n := n+1) (P := fun S => Nat.card (BoolMap S) = 2^b0 S) ?_ ?_ ?_ _ t e₂
 · rw [b0_empty, pow_zero, Nat.card_unique]
 · intro A _ _ x h o
   rw [o, pow_one, ← show Nat.card Bool = 2 by simp]
   exact Nat.card_congr (Equiv.ofBijective (fun f : BoolMap A => f x)
     ⟨fun f g d => ContinuousMap.ext fun y => (h f f.continuous y).trans (d.trans (h g g.continuous y).symm),
      fun b => ⟨ContinuousMap.const A b, rfl⟩⟩)
 intro A B i j a b d u v
 have l := finiteBelow_union i j a b (finiteBelow_inter_of_disjoint d)
 rw [b0_disjoint i j l d, card_disjoint_union i j d, u, v, pow_add]

end BoolMap

end

end OAI.Topology.AlexanderSpanier

namespace OAI.Topology.AlexanderSpanier

noncomputable section

open Function Set _root_.Topology TopologicalSpace Filter
open Module (finrank)
open scoped Classical

open Metric
variable (x : ℝ × ℝ) {r : ℝ}

lemma hasEuler_planar_sphere (e : 0 < r) : EulerBound (sphere x r) 2 0 := by
 let a := sphere x.1 r; let b := sphere x.2 r; let i := closedBall x.1 r; let j := closedBall x.2 r
 have eq : sphere x r = a ×ˢ j ∪ i ×ˢ b := by
    ext; simp only [Metric.sphere, mem_ofPred, mem_union, Prod.dist_eq, Set.mem_prod, a, b, i, j, mem_closedBall]; grind
 rw [eq]
 have el (x : ℝ) : sphere x r = {x+r} ∪ {x-r} := by
    ext; simp [abs_eq (le_of_lt e)]; grind
 have en (x : ℝ) : (sphere x r).ncard = 2 := by
    rw [el]
    have t:x+r≠x-r:=by linarith
    rw [← insert_eq, ncard_insert_of_notMem (s := {x-r}) t]
    simp
 have finite (x:ℝ):(sphere x r).Finite:=by rw [el]; exact Set.toFinite _
 have left y : EulerBound (({y} : Set ℝ) ×ˢ j) 1 1 :=
   EulerBound.convex (isCompact_singleton.prod (isCompact_closedBall ..))
   ((convex_singleton _).prod (convex_closedBall ..))
   ⟨(y, x.2), rfl, mem_closedBall_self e.le⟩
 have right y : EulerBound (i ×ˢ ({y} : Set ℝ)) 1 1 :=
   EulerBound.convex ((isCompact_closedBall ..).prod isCompact_singleton)
   ((convex_closedBall ..).prod (convex_singleton _)) ⟨(x.1, y), mem_closedBall_self e.le, rfl⟩
 have c : EulerBound ((a ×ˢ j) ∩ (i ×ˢ b)) 1 4 := by
    rw [prod_inter_prod, inter_eq_self_of_subset_left sphere_subset_closedBall,
        inter_eq_self_of_subset_right sphere_subset_closedBall]
    convert EulerBound.finiteSet ((finite _).prod (finite _)) using 1
    simp [ncard_prod, en]
 have l : EulerBound (a ×ˢ j) 1 (1+1) := by
   unfold a;rw [el, union_prod]
   refine (left _).disjoint_union (left _) (disjoint_left.mpr fun _ s t => ?_)
   have n := s.1.symm.trans t.1
   linarith
 have u : EulerBound (i ×ˢ b) 1 (1+1) := by
   unfold b;rw [el, prod_union]
   refine (right _).disjoint_union (right _) (disjoint_left.mpr fun _ s t => ?_)
   have n := s.2.symm.trans t.2
   linarith
 exact (l.weaken (m := 2) le_add_self).union (u.weaken (m := 2) le_add_self) c

lemma b0_planar_sphere (e : 0 < r) : b0 (sphere x r) = 1 := by
 have h := isConnected_sphere (show 1 < Module.rank ℝ (ℝ × ℝ) by
    rw [← Module.finrank_eq_rank]; simp) x e.le
 let := isPreconnected_iff_preconnectedSpace.mp h.isPreconnected
 exact b0_of_constant_bool (Classical.choice h.nonempty.to_subtype) (fun g hg y =>
    ((IsLocallyConstant.iff_continuous _).mpr hg).apply_eq_of_preconnectedSpace y _) (hasEuler_planar_sphere _ e).finiteBelow.finiteCohomology

lemma betti_one_pos_of_hole {E : Set (ℝ × ℝ)} (m : x ∉ E) (e : 0 < r) (z : sphere x r ⊆ E)
    (w : FiniteCohomology E) :
    1 ≤ betti E 1 := by
 have s : betti (sphere x r) 1 = 1 := by
    have q := (hasEuler_planar_sphere x e).euler_eq
    rw [euler_eq_betti_sub (hasEuler_planar_sphere _ e).finiteBelow, b0_planar_sphere _ e] at q
    omega
 nth_rw 1 [←s]
 have := w.finiteDimensional 1
 let f (p : E) := x+(r/dist p.val x) • (p.val-x)
 have d (p : E) : dist p.val x ≠ 0 := dist_ne_zero.mpr (fun g => m (g ▸ p.prop))
 have g (p : E) : f p ∈ sphere x r := by
    have := d p
    simp [f, norm_smul, abs_of_pos e, ← dist_eq_norm]
    field_simp
 let F (p : E) : sphere x r := ⟨f p, g p⟩
 have u : Continuous F := (continuous_const.add
    ((continuous_const.div (continuous_subtype_val.dist continuous_const) d).smul
    (continuous_subtype_val.sub continuous_const))).subtype_mk _
 have j : LeftInverse F (inclusion z) := fun p => by
    ext : 1; have t : dist p.val x = r := p.prop; simp [F, f, t, e.ne']
 exact LinearMap.finrank_le_finrank_of_injective (injective_of_retraction _ F
     (continuous_inclusion z) u j 1)

end

end OAI.Topology.AlexanderSpanier
