module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import OAI.NumberTheory.Transcendence.Geo.Betti.Interior
import Mathlib.Topology.EMetricSpace.Paracompact
import OAI.NumberTheory.Transcendence.Geo.Betti.Point
import OAI.NumberTheory.Transcendence.Geo.Cx.QisoLE
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# Morse bounds: Euclidean topology

Finite coefficients. A cohomology class is detected on a compactum, by
compactness of cochain choices solving finite coboundary problems.
For an open of real dimension d (open in a d-dimensional normed space),
in degrees ≥d all classes are constants (hence zero except degree 0).
Proved by induction, subdividing into slabs.
Applies also with fibers that are convex.

Along the way: vanishing propagation by Mayer–Vietoris,
and passage through homotopy equivalences.
-/

noncomputable section
open Set Filter Topology
namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Morse
open Betti

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

variable {A : Type} [AddCommGroup A] {i : ℤ}

public abbrev Van (A : Type) [AddCommGroup A] (X : Type) [TopologicalSpace X] (i : ℤ) :=
  Subsingleton (cohom A X i)

/-- Compactness principle. -/
public lemma van_of_compact [Finite A] (hi : 0 < i)
    (h : ∀ K : Set X, IsCompact K →
      ∃ (Y : Type) (_ : TopologicalSpace Y) (f : C(Y, X)),
        Van A Y i ∧ ∃ g : C(K, Y), ∀ x, f (g x) = x.val) :
    Van A X i := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ((n+1 : ℕ) : ℤ) = i := ⟨(i-1).toNat, by omega⟩
  have hn' : (n : ℤ) = i-1 := by omega
  refine subsingleton_of_forall_eq 0 (fun x => ?_)
  obtain ⟨c, hc, rfl⟩ := Cx.cl_surj x
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  let eqn (s : C(simplex (n+1), X)) : Set (C(simplex n, X) → A) :=
    {b | altSum (fun j => b (s.comp (face j))) = eval _ hn c s}
  suffices hh : (univ ∩ ⋂ s, eqn s).Nonempty by
    obtain ⟨b, -, hb⟩ := hh
    exact (Cx.cl_eq_zero hc).mpr
      ⟨(eval n hn').symm b, eval_ext _ hn (fun s => by
        rw [eval_d, AddEquiv.apply_symm_apply]; exact mem_iInter.mp hb s)⟩
  refine isCompact_univ.inter_iInter_nonempty _ ?_ ?_
  · intro s
    refine isClosed_eq ?_ continuous_const
    have : Continuous (fun b : C(simplex n, X) → A => fun j => b (s.comp (face j))) :=
      continuous_pi (fun _ => continuous_apply _)
    exact (continuous_of_discreteTopology (f := altSum)).comp this
  · intro u
    let K := ⋃ s ∈ u, range s
    obtain ⟨Y, _, f, van, g, w⟩ := h K (u.finite_toSet.isCompact_biUnion (fun s _ => isCompact_range s.continuous))
    let k := f.comp g
    have z : (cochain A K).cl ((pull A k).f i c) = 0 := by
      rw [← Cx.Hom.H_cl _ hc]
      unfold k
      rw [pull_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply, van.elim ((pull A f).H i _) 0, map_zero]
    obtain ⟨b, hb⟩ := (Cx.cl_eq_zero (hc.map (pull A k))).mp z
    have kinj : Function.Injective k := fun x y e => Subtype.ext ((w x).symm.trans (e.trans (w y)))
    obtain ⟨b, rfl⟩ := pull_surjective k kinj b
    rw [Cx.Hom.comm] at hb
    refine ⟨eval _ hn' b, trivial, mem_iInter₂.mpr (fun s hs => ?_)⟩
    let t : C(simplex (n+1), K) := ⟨fun x => ⟨s x, mem_iUnion₂.mpr ⟨s, hs, x, rfl⟩⟩,
      s.continuous.subtype_mk _⟩
    have e := congrArg (fun v => eval _ hn v t) hb
    have fac : k.comp t = s := ContinuousMap.ext fun _ => w _
    simp only [eval_pull, fac, eval_d] at e
    exact e

/-! ## Generation from a point -/

open Function (Surjective)

@[expose] public def Spanned (A : Type) [AddCommGroup A] (X : Type) [TopologicalSpace X] (i : ℤ) :=
  Surjective ((pull A (.const X ())).H i)

public lemma van_empty [IsEmpty X] : Van A X i := by
  change Subsingleton ((cochain A X).H i)
  infer_instance

public lemma Van.spanned (h : Van A X i) : Spanned A X i :=
  fun _ => ⟨0, h.elim ..⟩

public lemma Spanned.van (h : Spanned A X i) (hi : i ≠ 0) : Van A X i :=
  have : Subsingleton (cohom A Unit i) := cohom_subsingleton_unit hi
  h.subsingleton

public lemma Spanned.surjective (h : Spanned A X i) (f : C(X, Y)) : Surjective ((pull A f).H i) := by
  intro x
  obtain ⟨y, rfl⟩ := h x
  exact ⟨(pull A (.const Y ())).H i y, by rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← pull_comp]; rfl⟩

lemma Spanned.via (h : Spanned A Y i) (f : C(X, Y)) (hf : Surjective ((pull A f).H i)) :
    Spanned A X i := by
  intro x
  obtain ⟨y, rfl⟩ := hf x
  obtain ⟨z, rfl⟩ := h y
  exact ⟨z, by rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← pull_comp]; rfl⟩

public lemma Spanned.homeo (e : X ≃ₜ Y) (h : Spanned A Y i) : Spanned A X i :=
  h.via e (fun x => ⟨(pull A e.symm).H i x, by
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← pull_comp]
    simp⟩)

lemma spanned_sub [Subsingleton X] : Spanned A X i := by
  cases isEmpty_or_nonempty X
  · exact van_empty.spanned
  intro x
  refine ⟨(pull A (.const Unit (Classical.ofNonempty : X))).H i x, ?_⟩
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← pull_comp, Subsingleton.elim (ContinuousMap.comp _ _) (ContinuousMap.id X), pull_id, Cx.Hom.id_H]
  rfl

public lemma Van.union {s t : Set X} (hs : IsOpen s) (ht : IsOpen t)
    (us : Van A s i) (ut : Van A t i)
    (h : Spanned A (s ∩ t : Set X) (i-1)) : Van A (s ∪ t : Set X) i := by
  let u := ContinuousMap.inclusion (inter_subset_left (s := s) (t := t))
  let v := ContinuousMap.inclusion (subset_union_right (s := s) (t := t))
  have : Subsingleton (relCohom A u i) := (Cx.fiber.H_zero_iff (sub_add_cancel i 1) _).mpr
    ⟨h.surjective u, fun _ _ _ => us.elim ..⟩
  have rel : Subsingleton (relCohom A v i) := by
    refine (relPull_opens u v (.inclusion subset_union_left) (.inclusion inter_subset_right) ?_
      (.inclusion subset_union_right (ht.preimage continuous_subtype_val))
      (.inclusion subset_union_left (hs.preimage continuous_subtype_val)) ?_ i).injective.subsingleton
    · refine TopCart.of_isEmbedding (.inclusion inter_subset_left) (.inclusion subset_union_right) (map_continuous _) (fun _ => rfl) ?_
      rintro x ⟨y, e⟩
      have : y.val = x.val := congrArg Subtype.val e
      exact ⟨⟨x, x.property, this ▸ y.property⟩, rfl⟩
    · intro y
      rcases y.property with h|h
      · exact .inr ⟨⟨y, h⟩, rfl⟩
      · exact .inl ⟨⟨y, h⟩, rfl⟩
  exact ((Cx.fiber.H_zero_iff (sub_add_cancel i 1) _).mp rel).2.subsingleton

/-! ## Open sets with convex fibers -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma spanned_fibers [FiniteDimensional ℝ E] {U : Set (E × F)} (ho : IsOpen U)
    (hc : ∀ x, Convex ℝ {y | (x, y) ∈ U})
    (ih : ∀ V : Set E, IsOpen V → Spanned A V i) :
    Spanned A U i := by
  let V := Prod.fst '' U
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const (fun x : V => hc x) (by
    rintro ⟨_, ⟨⟨x, y⟩, h, rfl⟩⟩
    exact ⟨y, (ho.preimage (continuous_subtype_val.prodMk continuous_const)).mem_nhds h⟩)
  let f : C(U, V) := ⟨fun z => ⟨z.val.1, _, z.property, rfl⟩, by fun_prop⟩
  let s : C(V, U) := ⟨fun x => ⟨(_, g x), hg x⟩, by fun_prop⟩
  have hom : (s.comp f).Homotopic (.id _) := by
    refine ⟨⟨⟨fun q => ⟨(q.2.val.1, (1-q.1.val) • g (f q.2) + q.1.val • q.2.val.2),
      hc (q.2.val.1) (hg (f q.2)) q.2.property (sub_nonneg.mpr q.1.property.2) q.1.property.1
      (sub_add_cancel ..)⟩, by fun_prop⟩, ?_, ?_⟩⟩
    · intro; simp [s, f]
    · intro; simp
  refine (ih V (isOpenMap_fst _ ho)).via f (fun x => ⟨(pull A s).H i x, ?_⟩)
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← pull_comp, pull_H_homotopic hom,
    pull_id, Cx.Hom.id_H]
  rfl

variable [FiniteDimensional ℝ E]

/-- Finite union of slabs. Add the slab with rightmost left endpoint last;
then overlap has convex fibers too. -/
lemma slabs (hi : 0 < i)
    (ih : ∀ j ≥ i-1, ∀ V : Set E, IsOpen V → Spanned A V j)
    {ι : Type} (V : ι → Set E) (ho : ∀ t, IsOpen (V t)) (a b : ι → ℝ) (s : Finset ι) :
    Van A (⋃ t ∈ s, V t ×ˢ Ioo (a t) (b t)) i := by
  classical
  let D t := V t ×ˢ Ioo (a t) (b t)
  have dop t : IsOpen (D t) := (ho t).prod isOpen_Ioo
  have op (s : Finset ι) : IsOpen (⋃ t ∈ s, D t) := isOpen_biUnion (fun t _ => dop t)
  induction s using Finset.strongInductionOn with
  | _ s hr =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · rw [show (⋃ t ∈ (∅ : Finset ι), D t) = ∅ by simp]
      apply van_empty
    obtain ⟨t, ht, hmax⟩ := s.exists_max_image a hs
    rw [← Finset.insert_erase ht, Finset.set_biUnion_insert]
    apply Van.union (dop t) (op _)
    · refine (spanned_fibers (dop t) (fun x => ?_) (ih i (by omega))).van hi.ne'
      refine Set.OrdConnected.convex (Set.ordConnected_iff.mpr (fun y hy z hz _ u h => ?_))
      exact ⟨hy.1, hy.2.1.trans_le h.1, h.2.trans_lt hz.2.2⟩
    · exact hr _ (Finset.erase_ssubset ht)
    · refine spanned_fibers ((dop t).inter (op _)) (fun x => ?_) (ih _ le_rfl)
      refine Set.OrdConnected.convex (Set.ordConnected_iff.mpr (fun y hy z hz _ u h => ?_))
      obtain ⟨r, hr, hxr, hzr⟩ := mem_iUnion₂.mp hz.2
      have hu := hy.1.2.1.trans_le h.1
      exact ⟨⟨hy.1.1, hu, h.2.trans_lt hz.1.2.2⟩,
        mem_iUnion₂.mpr ⟨r, hr, hxr, (hmax _ (Finset.mem_of_mem_erase hr)).trans_lt hu,
          h.2.trans_lt hzr.2⟩⟩

variable [Finite A]

lemma strip {U : Set (E × ℝ)} (ho : IsOpen U) (hi : 0 < i)
    (ih : ∀ j ≥ i-1, ∀ V : Set E, IsOpen V → Spanned A V j) :
    Van A U i := by
  choose V a b hv mem sub using show ∀ x : U, ∃ V a b, IsOpen V ∧
      x.val ∈ V ×ˢ Ioo a b ∧ V ×ˢ Ioo a b ⊆ U from by
    rintro ⟨⟨x, y⟩, h⟩
    obtain ⟨v, w, hv, hw, hx, hy, sub⟩ := isOpen_prod_iff.mp ho x y h
    obtain ⟨a, b, h, h'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hw.mem_nhds hy)
    exact ⟨v, a, b, hv, ⟨hx, h⟩, fun _ h => sub ⟨h.1, h' h.2⟩⟩
  refine van_of_compact hi (fun K hK => ?_)
  obtain ⟨s, hs⟩ := (hK.image continuous_subtype_val).elim_finite_subcover
    (fun x => V x ×ˢ Ioo (a x) (b x))
    (fun x => (hv x).prod isOpen_Ioo) (by rintro _ ⟨x, -, rfl⟩; exact mem_iUnion.mpr ⟨_, mem x⟩)
  refine ⟨_, _, .inclusion (iUnion₂_subset (fun x _ => sub x)), slabs hi ih V hv a b s,
    ⟨fun x => ⟨_, hs ⟨_, x.property, rfl⟩⟩, by fun_prop⟩, fun _ => rfl⟩

open Module

lemma euclidean {U : Set E} (ho : IsOpen U) (hi : (finrank ℝ E : ℤ) ≤ i) :
    Spanned A U i := by
  generalize hd : finrank ℝ E = d at hi
  induction d generalizing E i with
  | zero =>
    have := finrank_zero_iff.mp hd
    exact spanned_sub
  | succ d ih =>
    have dim : finrank ℝ (Fin d → ℝ) = d := by simp
    have eq : finrank ℝ ((Fin d → ℝ) × ℝ) = finrank ℝ E := by simp [hd, finrank_prod]
    obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq eq
    have v := strip (ho.preimage e.continuous) (show 0 < i by omega)
      (fun j hj V hV => ih hV dim (by omega))
    exact Spanned.homeo (e.toHomeomorph.subtype (fun _ => Iff.rfl)).symm v.spanned

public lemma fibers {U : Set (E × F)} (ho : IsOpen U)
    (hc : ∀ x, Convex ℝ {y | (x, y) ∈ U})
    (hi : (finrank ℝ E : ℤ) ≤ i) : Spanned A U i :=
  spanned_fibers ho hc (fun _ h => euclidean h hi)

end

/-! ## The cut criterion

Assume local patches supporting a notion of "good set" that
* contains strict sublevels of the perturbed norm,
* is closed under intersections,
* ensures top generation on intersection with the patch.

Then we show vanishing in degree above that "top" degree.

We reduce to an open ball by compact detection. Inside that ball use a
fixed finite subcover and perturbations, one for each patch.
Thus we can do a discrete induction (upward in radius) using recombination
of many small cuts.
-/

variable {G : Type} [NormedAddCommGroup G]

@[expose] public def profile (y : G) (t : ℝ) (z : G) :=
  ‖z‖ ^ 2 - t * ‖z - y‖ ^ 2

/-- Data and properties of one local patch. -/
public structure Patch (A : Type) [AddCommGroup A] (i : ℤ) (g : X → G) where
  domain : Set X
  isOpen : IsOpen domain
  good : Set X → Prop
  inter {s t} : good s → good t → good (s ∩ t)
  perturb (y : G) : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ l, good {x | profile y t (g x) < l}
  spanned {s} (ho : IsOpen s) (hs : good s)
    (j : ℤ) (hj : i-1 ≤ j) : Spanned A (s ∩ domain : Set X) j

variable {g : X → G}

lemma reunion (hi : i ≠ 0) (p : Patch A i g)
    {s c : Set X} (ho : IsOpen s) (hc : IsOpen c) (hs : p.good s) (h : p.good c)
    (cut : s ⊆ c ∪ p.domain)
    (van : Van A (s ∩ c : Set X) i) : Van A s i := by
  rw [show s = (s ∩ c) ∪ (s ∩ p.domain) from
    (inter_eq_self_of_subset_left cut).symm.trans (inter_union_distrib_left ..)]
  refine Van.union (ho.inter hc) (ho.inter p.isOpen) van
    ((p.spanned ho hs i (by omega)).van hi) ?_
  rw [← inter_assoc, inter_eq_self_of_subset_left (inter_subset_left (s := s) (t := c))]
  exact p.spanned (ho.inter hc) (p.inter hs h) _ le_rfl

lemma all_cuts {ι : Type} (hi : i ≠ 0)
    (p : ι → Patch A i g) (c : ι → Set X) (hc : ∀ y, IsOpen (c y))
    (good : ∀ y z, (p z).good (c y))
    (s : Set X) (ho : IsOpen s) (hs : ∀ y, (p y).good s)
    (cut : ∀ y, s ⊆ c y ∪ (p y).domain)
    (J : Finset ι)
    (van : ∀ r : Set X, IsOpen r → (∀ y, (p y).good r) → r ⊆ s →
      (∀ y ∈ J, r ⊆ c y) → Van A r i) : Van A s i := by
  classical
  induction J using Finset.induction_on generalizing s with
  | empty => exact van s ho hs (Subset.refl _) (by simp)
  | @insert y J _ ih =>
    refine reunion hi (p y) ho (hc y) (hs y) (good y y) (cut y)
      (ih (s ∩ c y) (ho.inter (hc y)) (fun z => (p z).inter (hs z) (good y z))
        (fun z => inter_subset_left.trans (cut z)) (fun r hr gr sub deep =>
          van _ hr gr (sub.trans inter_subset_left) ?_))
    simpa using And.intro (sub.trans inter_subset_right) deep

lemma lower {ι : Type} [Fintype ι] (hi : i ≠ 0) (hg : Continuous g)
    (p : ι → Patch A i g) (a : ι → G) (cost : ι → ℝ) (pos : ∀ y, 0 < cost y)
    (near : ∀ y x, ‖g x - a y‖^2 < 2 * cost y → x ∈ (p y).domain)
    (U : Set X) (hU : IsOpen U) (good : ∀ y, (p y).good U)
    (cov : ∀ x ∈ U, ∃ y, ‖g x - a y‖^2 < cost y)
    (L : ℝ) (bound : ∀ x ∈ U, ‖g x‖^2 ≤ L) :
    Van A U i := by
  obtain ⟨t, pert, ht⟩ : ∃ t, (∀ y z l, (p z).good {x | profile (a y) t (g x) < l}) ∧ 0 < t :=
    Eventually.exists (f := 𝓝[>] (0 : ℝ))
      (((eventually_all.mpr (fun y => eventually_all.mpr (fun z =>
        (p z).perturb (a y)))).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
  obtain ⟨δ, le, hδ⟩ : ∃ δ, (∀ y, δ < t * cost y) ∧ 0 < δ :=
    Eventually.exists (f := 𝓝[>] (0 : ℝ))
      (((eventually_all.mpr (fun y => gt_mem_nhds (mul_pos ht (pos y)))).filter_mono
        nhdsWithin_le_nhds).and self_mem_nhdsWithin)
  obtain ⟨n, hn⟩ := exists_nat_gt (L / δ)
  suffices ∀ (s : Set X), IsOpen s → (∀ y, (p y).good s) → s ⊆ U →
      (∀ x ∈ s, ‖g x‖^2 < n * δ) → Van A s i from
    this U hU good (Subset.refl _) (fun x hx => (bound x hx).trans_lt ((div_lt_iff₀ hδ).mp hn))
  clear bound hU good hn
  induction n with
  | zero =>
    intro s _ _ _ bd
    have : IsEmpty s := ⟨fun x => not_lt_of_ge (sq_nonneg _) (by simpa using bd x x.property)⟩
    exact van_empty
  | succ n ih =>
    intro s ho hs sub bd
    let c (y : ι) := {x | profile (a y) t (g x) < n * δ - t * cost y}
    refine all_cuts hi p c (fun y => isOpen_lt (by unfold profile; fun_prop) continuous_const)
      (fun y z => pert y z _) s ho hs ?_ Finset.univ ?_
    · intro y x hx
      by_cases h : ‖g x - a y‖^2 < 2 * cost y
      · exact .inr (near y x h)
      left
      specialize bd x hx
      push_cast at bd
      change profile _ _ _ < _
      unfold profile
      linarith [mul_le_mul_of_nonneg_left (not_lt.mp h) ht.le, le y]
    · intro r hr gr sr deep
      refine ih r hr gr (sr.trans sub) (fun x hx => ?_)
      obtain ⟨y, hy⟩ := cov x (sub (sr hx))
      have h : profile _ _ _ < _ := deep y (Finset.mem_univ y) hx
      unfold profile at h
      linarith [mul_lt_mul_of_pos_left hy ht]

/-- Cut criterion. -/
public theorem van [Finite A] [ProperSpace G] (hg : IsClosedEmbedding g)
    (local_patch : ∀ x, ∃ p : Patch A i g, x ∈ p.domain)
    (hi : 0 < i) :
    Van A X i := by
  choose p hp using local_patch
  choose cost pos near using show ∀ y : X, ∃ c : ℝ, 0 < c ∧
      ∀ x, ‖g x - g y‖ ^ 2 < 2 * c → x ∈ (p y).domain from by
    intro y
    have h := (p y).isOpen.mem_nhds (hp y)
    rw [hg.isInducing.nhds_eq_comap] at h
    obtain ⟨s, hs, h⟩ := h
    obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hs
    refine ⟨ε^2 / 2, by positivity, fun x hx => h (he ?_)⟩
    rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le]
    linarith
  refine van_of_compact hi (fun K hK => ?_)
  obtain ⟨R, hR⟩ := (hK.image hg.continuous.norm).bddAbove
  let r := max R 0 + 1
  have rp : 0 < r := by unfold r; positivity
  let U := {x | ‖g x‖ < r}
  have ku : K ⊆ U := fun x hx =>
    ((hR ⟨_, hx, rfl⟩).trans (le_max_left ..)).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  refine ⟨U, _, ⟨_, continuous_subtype_val⟩, ?_, .inclusion ku, fun _ => rfl⟩
  obtain ⟨s, hs⟩ := (hg.isCompact_preimage (isCompact_closedBall 0 r)).elim_finite_subcover
    (fun y => {x | ‖g x - g y‖^2 < cost y})
    (fun y => isOpen_lt (((hg.continuous.sub continuous_const).norm).pow 2) continuous_const)
    (fun x _ => mem_iUnion.mpr ⟨x, by simpa using pos x⟩)
  refine lower hi.ne' hg.continuous (fun y : s => p y) (fun y => g y) (fun y => cost y)
    (fun y => pos y) (fun y => near y)
    U (isOpen_lt hg.continuous.norm continuous_const) ?_ ?_ (r^2)
    (fun x hx => ((sq_lt_sq₀ (norm_nonneg _) rp.le).mpr hx).le)
  · intro y
    have hz := ((p y).perturb 0).self_of_nhds (r^2)
    simpa only [profile, zero_mul, sub_zero, sq_lt_sq₀ (norm_nonneg _) rp.le] using hz
  · intro x hx
    obtain ⟨y, hy, e⟩ := mem_iUnion₂.mp (hs (show g x ∈ Metric.closedBall 0 r by
      simpa using le_of_lt hx))
    exact ⟨⟨y, hy⟩, e⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Morse
