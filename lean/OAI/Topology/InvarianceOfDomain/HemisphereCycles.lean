import OAI.AlgebraicTopology.Excision

/-!
Symmetrization under an involution gives hemisphere cycles over the field of two elements. The
hemisphere homology class is independent of compatible choices and can be suspended.
-/

namespace OAI.Topology.InvarianceOfDomain

open Function Set _root_.Topology TopologicalSpace Filter Metric ContinuousMap
open OAI.AlgebraicTopology.SingularHomology OAI.AlgebraicTopology.NatChainComplex
  OAI.AlgebraicTopology.NatChainComplex.Subcomplex

noncomputable section
variable {n i m : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

abbrev ModTwo := ZMod 2

/-- A continuous involution of a topological space. -/
structure Involution (X : Type*) [TopologicalSpace X] where
  op : C(X, X)
  involutive : Involutive op

variable (p : Involution X) (q : Involution Y)

private theorem add_self {M : Type*} [AddCommGroup M] [Module ModTwo M] (v : M) : v+v = 0 := by
  rw [← show (1 : ModTwo) • v = v from one_smul _ _, ← add_smul, show (1 : ModTwo)+1 =
      0 from by decide, zero_smul]

namespace Involution

abbrev chainMap := pushforward p.op (k := ModTwo)

abbrev symmetrize := Hom.add (Hom.id _) p.chainMap

@[simp] lemma symmetrize_apply (x : Chains ModTwo X i) : p.symmetrize.f x = x+p.chainMap.f x := rfl

lemma chainMap_comp_self : p.chainMap.trans p.chainMap = Hom.id _ := by
  rw [chainMap, pushforward_comp, show p.op.comp p.op = ContinuousMap.id _ from ContinuousMap.ext
      p.involutive, pushforward_id]

lemma chainMap_involutive (v : Chains ModTwo X i) : p.chainMap.f (p.chainMap.f v) = v :=
  congrArg (fun f : Hom (chain ModTwo X) (chain ModTwo X) => f.f v) p.chainMap_comp_self

lemma symmetrize_sq (v : Chains ModTwo X i) : p.symmetrize.f (p.symmetrize.f v) = 0 := by
  simp_rw [symmetrize_apply, map_add, p.chainMap_involutive]; rw [add_comm _ v, add_self]

private theorem induced_eq_self (U : (chain ModTwo X).HasSingleGenerator i)
    (v : ReducedGroup ModTwo X i) :
    p.chainMap.homologyMap i v = v := by
  obtain ⟨e⟩ := U.homology_equiv
  by_cases h : v = 0
  · rw [h, map_zero]
  have t : Injective (p.chainMap.homologyMap i) := by
    apply LeftInverse.injective (g := p.chainMap.homologyMap i); intro x
    exact LinearMap.congr_fun ((p.chainMap.homologyMap_comp p.chainMap).symm.trans
        ((congrArg (fun g => Hom.homologyMap g i) p.chainMap_comp_self).trans Hom.homologyMap_id)) x
  have k (a) (ha : a ≠ (0 : ReducedGroup ModTwo X i)) : e a = 1 := by
    generalize r : e a = z
    have v : z ≠ 0 := r ▸ (mt e.map_eq_zero_iff.mp ha)
    revert v; clear r; decide +revert
  apply e.injective; exact (k _ (mt (map_eq_zero_iff _ t).mp h)).trans (k _ h).symm

private lemma isBoundary_symmetrize {v : Chains ModTwo X i}
    (d : (chain ModTwo X).HasSingleGenerator m) (t : (chain ModTwo X).IsCycle v) :
    (chain ModTwo X).IsBoundary (p.symmetrize.f v) := by
  by_cases h : i = m
  · subst i
    apply (cl_zero (p.symmetrize.map_cycle t)).mp
    rw [← p.symmetrize.homologyMap_cl t]
    unfold symmetrize; rw [Hom.homologyMap_add, Hom.homologyMap_id, LinearMap.add_apply, LinearMap.id_apply, p.induced_eq_self d, add_self]
  exact d.exactAt_of_ne _ h _ (p.symmetrize.map_cycle t)

/-- A sequence of hemisphere chains, each bounded by the symmetric cycle in the preceding
dimension. -/
def IsHemisphereCycle : (i : ℕ) → Chains ModTwo X i → Prop
| 0, x => x=basisChain default
| i+1, x => ∃ y : Chains ModTwo X (i+1), p.symmetrize.f y=x ∧ IsHemisphereCycle i ((chain ModTwo X).d y)

lemma symmetrize_eq_zero (x : Chains ModTwo X i) (h : p.IsHemisphereCycle i x) :
    p.symmetrize.f x = 0 := by
  cases i with
  | zero =>
    rw [h, symmetrize_apply, chainMap, pushforward_basisChain, Subsingleton.elim (p.op.comp _)
        (default : Simplex X 0), add_self]
  | succ n => obtain ⟨w,rfl,-⟩ := h; exact p.symmetrize_sq _

lemma cycle (x : Chains ModTwo X i) (h : p.IsHemisphereCycle i x) : (chain ModTwo X).IsCycle x := by
  cases i with
  | zero => exact IsCycle.degree_zero _
  | succ n => obtain ⟨w,rfl,h⟩ := h; exact (IsCycle.iff_d_eq_zero _).2 ((p.symmetrize.comm w).trans (p.symmetrize_eq_zero _ h))

private lemma symmetrize_natural {f : C(X, Y)} (h : ∀ x, f (p.op x) = q.op (f x))
    (x : Chains ModTwo X i) :
    q.symmetrize.f ((pushforward f).f x) = (pushforward f).f (p.symmetrize.f x) := by
  rw [symmetrize_apply, symmetrize_apply, map_add]; unfold chainMap; rw [pushforward_comp_apply, pushforward_comp_apply]
  rw [show q.op.comp f = f.comp p.op from (ContinuousMap.ext fun x => (h x).symm)]

theorem map_hemisphere (f : C(X, Y)) (h : ∀ x, f (p.op x) = q.op (f x)) (x : Chains ModTwo X i) :
    p.IsHemisphereCycle i x → q.IsHemisphereCycle i ((pushforward f).f x) := by
  induction i with
  | zero =>
    intro t; rw [show x = basisChain default from t, pushforward_basisChain, Subsingleton.elim (f.comp _) (default : Simplex Y 0)]
    rw [IsHemisphereCycle]
  | succ n ih =>
    rintro ⟨v, rfl, g⟩
    rw [IsHemisphereCycle]
    exact ⟨(pushforward f).f v, p.symmetrize_natural q h _, (pushforward f).comm v |>.symm ▸ ih _ g⟩

private theorem compare_hemispheres (d : (chain ModTwo X).HasSingleGenerator n) (h : i < n)
    (x y : Chains ModTwo X i) :
    p.IsHemisphereCycle i x → p.IsHemisphereCycle i y → ∃ a : Chains ModTwo X (i+1),
      (chain ModTwo X).d a = x-y ∧ p.symmetrize.f a = 0 := by
  induction i with
  | zero => intro a b; rw [a,b,sub_self]; exact ⟨0,map_zero _,map_zero _⟩
  | succ i ih =>
    rintro ⟨v, rfl, m⟩ ⟨w, rfl, k⟩
    obtain ⟨z, u, b⟩ := ih (by omega) _ _ m k
    have a : (chain ModTwo X).IsCycle (v-w-z) :=
      (IsCycle.iff_d_eq_zero _).2 (by rw [map_sub, map_sub, u, sub_self])
    obtain ⟨t, r⟩ := d.exactAt_of_ne (i+1) (Nat.ne_of_lt h) _ a
    refine ⟨p.symmetrize.f t, ?_, p.symmetrize_sq t⟩
    rw [p.symmetrize.comm, r, map_sub, map_sub, b, sub_zero]

theorem hemisphere_class_eq (d : (chain ModTwo X).HasSingleGenerator n) (x y : Chains ModTwo X n)
    (h : p.IsHemisphereCycle n x) (k : p.IsHemisphereCycle n y) :
    cl x (p.cycle x h) = cl y (p.cycle y k) := by
  apply (cl_eq ..).mpr
  cases n with
  | zero => rw [h,k,sub_self]; exact IsBoundary.zero
  | succ n =>
    obtain ⟨v, rfl, a⟩ := h
    obtain ⟨w, rfl, b⟩ := k
    obtain ⟨t, c, l⟩ := p.compare_hemispheres d (Nat.lt_add_one n) _ _ a b
    have i : (chain ModTwo X).IsCycle (v-w-t) :=
      (IsCycle.iff_d_eq_zero _).2 (by rw [map_sub, map_sub, c, sub_self])
    have H := p.isBoundary_symmetrize d i
    rwa [map_sub, map_sub, l, sub_zero] at H

end Involution

end

end OAI.Topology.InvarianceOfDomain

namespace OAI.Topology.InvarianceOfDomain

open Function Set _root_.Topology TopologicalSpace Filter Metric ContinuousMap
open OAI.AlgebraicTopology.SingularHomology OAI.AlgebraicTopology.NatChainComplex
  OAI.AlgebraicTopology.NatChainComplex.Subcomplex

noncomputable section
variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace Involution
variable (p : Involution X)
variable {A B : Set X} {a b : Chains ModTwo X (n+1)}

private theorem boundary_in_intersection (w : univ ⊆ interior A ∪ interior B) (x : SupportedOn A a)
    (y : SupportedOn B b)
    (d : d' a = d' b) (b0 : (chain ModTwo X).IsBoundary (a-b)) :
    ∃ e : Chains ModTwo X (n+1), SupportedOn A e ∧ SupportedOn B e ∧ d' e = d' a := by
  let T := subspaceChains ModTwo A; let W := subspaceChains ModTwo B
  let f := T.diagonal W; let g := T.difference W; let V := T.inter W
  let j : (T.obj.biprod W.obj).M (n+1) := (T.term _ x, W.term _ y)
  let K : V.obj.M n := ⟨d' a, x.δ, d.symm ▸ y.δ⟩
  have c : K.1 = d' a := rfl
  have d0 : (T.obj.biprod W.obj).d j = f.f K := Prod.ext rfl (Subtype.ext d.symm)
  have m : (T.plus W).inc.f (g.f j) = a-b := T.difference_apply W _
  have p : V.obj.IsCycle K := (V.isCycle_iff _).2 (IsCycle.d a)
  have H : (T.plus W).obj.IsCycle (g.f j) := by
    apply (IsCycle.iff_d_eq_zero _).2
    rw [g.comm, d0]; exact ((T.shortExact_sum W).exactAtMiddle _).apply_apply_eq_zero _
  have U := ShortExact.δ_cl (T.shortExact_sum W) H p (Eq.refl (g.f j)) d0
  have I : (T.plus W).obj.IsBoundary (g.f j) :=
    (T.plus W).inc.injective_iff.mp ((cover_quasiIso (k := ModTwo) w) (n+1)).1 _ H (m.symm ▸ b0)
  rw [(cl_zero H).mpr I, map_zero] at U
  obtain ⟨e, k⟩ := (cl_zero p).mp U.symm; exact ⟨e.val, e.prop.1, e.prop.2, congrArg (fun x : V.obj.M n => x.val) k⟩

abbrev HasGenerator (n : ℕ) :=
  ∃ x : Chains ModTwo X n, p.IsHemisphereCycle n x ∧ ¬(chain ModTwo X).IsBoundary x

private theorem neg_eq_self {M : Type*} [AddCommGroup M] [Module ModTwo M] (u : M) : -u = u := by
  have h : u+u=0 := by rw [← show (1:ModTwo) • u=u from one_smul _ _, ← add_smul, show (1:ModTwo)+1=0 from by decide, zero_smul]
  exact (eq_neg_of_add_eq_zero_right h).symm

variable (q : Involution Y)

theorem suspend_generator (l : univ ⊆ interior A ∪ interior B) (h : MapsTo p.op A B)
    (d : (chain ModTwo A).ExactAt n)
    (e : C(Y,↥(A∩B))) (w : Injective ((pushforward (k := ModTwo) e).homologyMap n))
    (k : ∀ y, p.op (e y).val = (e (q.op y)).val)
    (t : q.HasGenerator n) : p.HasGenerator (n+1) := by
  obtain ⟨y, H, m⟩ := t
  let z : Chains ModTwo ↥(A∩B) n := (pushforward e).f y
  have C := (pushforward e).map_cycle (q.cycle y H)
  let α := subtypeInclusion (A∩B)
  let x : Chains ModTwo X n := (pushforward α).f z
  have v : p.IsHemisphereCycle n x := by unfold x z; rw [pushforward_comp_apply]; exact q.map_hemisphere p (α.comp e) (fun y => (k y).symm) _ H
  have r (i : Chains ModTwo ↥(A ∩ B) n) : SupportedOn (A∩B) ((pushforward α).f i) :=
    ((subspaceMap (A∩B)).f i).prop
  let T := subspaceChains ModTwo A
  obtain ⟨b, u⟩ :=
    ((Hom.exactAt_iff _ (subspaceMap_quasiIso (k := ModTwo) A n)).1 d)
      (T.term x ((r z).mono inter_subset_left))
    ((T.isCycle_iff _).2 (p.cycle x v))
  have u : (chain ModTwo X).d b.val = x := congrArg (fun t : T.obj.M n => t.val) u
  refine ⟨p.symmetrize.f b.val, ⟨b.val, rfl, u.symm ▸ v⟩, fun j => ?_⟩
  rw [p.symmetrize_apply] at j
  let g := p.chainMap.f b.val
  have a : d' g = d' b.val := by
    unfold g d'; rw [p.chainMap.comm, u]
    have k := p.symmetrize_eq_zero x v; rw [symmetrize_apply] at k; exact (eq_neg_of_add_eq_zero_right k).trans (neg_eq_self _)
  obtain ⟨f, a, b, w'⟩ :=
    boundary_in_intersection l b.prop (b := g) (pushforward_mapsInto p.op h _ b.prop) a.symm
    (by rw [sub_eq_add_neg, neg_eq_self]; exact j)
  exact m ((pushforward e).injective_iff.mp w _ (q.cycle y H) ((subspaceMap (A∩B)).injective_iff.mp
        ((subspaceMap_quasiIso (A∩B) n).1) z C
    ⟨(subspaceChains ModTwo (A∩B)).term f (supportedOn_inter a b), Subtype.ext (w'.trans u)⟩))

end Involution
end

end OAI.Topology.InvarianceOfDomain
