module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Units
public import OAI.NumberTheory.Transcendence.Geo.Betti.Relative
public import OAI.NumberTheory.Transcendence.Geo.Cx.HBCExact
import OAI.NumberTheory.Transcendence.Geo.Betti.Interior
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Mayer–Vietoris finiteness

Singular cohomology for spaces of finite type is finite (over
noetherian coefficients) and commutes with flat scalar extension.
-/

public section
noncomputable section

open Set

namespace OAI.NumberTheory.Transcendence.Betti

open Cx

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

namespace MVFinite

lemma exists_bound (h : MVFinite X) : ∃ d, SmallMV X d := by
  induction h with
  | empty => exact ⟨0,.empty⟩
  | unit => exact ⟨_,.contractible⟩
  | homotopyEquiv _ e ih => exact ih.imp fun _ h => h.homotopyEquiv e
  | cover hs ht h _ _ _ i j k =>
    obtain ⟨a,ha⟩ := i
    obtain ⟨b,hb⟩ := j
    obtain ⟨c,hc⟩ := k
    exact ⟨max (max a b) (c+1), SmallMV.cover hs ht h
      (ha.mono (by omega)) (hb.mono (by omega)) (hc.mono (by omega))⟩

section

variable (R A : Type) [Ring R] [AddCommGroup A] [Module R A]

lemma finite_support (h : MVFinite X) : {n | ¬ Subsingleton (cohom A X n)}.Finite := by
  obtain ⟨d,hd⟩ := h.exists_bound
  exact (finite_Icc 0 d).subset fun n hn =>
    ⟨le_of_not_gt fun e => hn (cohom_subsingleton_neg e),
      le_of_not_gt fun e => hn (hd.vanishing _ _ e)⟩

omit [Module R A] in
private lemma noeth_exact
    {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    {f : M →+ N} {g : N →+ P} (h : Function.Exact f g)
    (hf : ∀ (r : R) x, f (r • x) = r • f x)
    (hg : ∀ (r : R) y, g (r • y) = r • g y)
    (hM : IsNoetherian R M) (hP : IsNoetherian R P) :
    IsNoetherian R N :=
  isNoetherian_of_range_eq_ker { f with map_smul' := hf } { g with map_smul' := hg }
    (SetLike.ext fun x => (h x).symm)

private lemma noeth_rel (u : C(Y, X)) (n : ℤ)
    (hx : IsNoetherian R (cohom A X n)) (hy : IsNoetherian R (cohom A Y (n-1))) :
    IsNoetherian R (relCohom A u n) :=
  noeth_exact R ((fiber.les _).left (sub_add_cancel n 1)) (fiber.δ_smul _) fiber.linear_π.H_smul hy hx

theorem isNoetherian [IsNoetherian R A] (h : MVFinite X) (n : ℤ) :
    IsNoetherian R (cohom A X n) := by
  induction h generalizing n with
  | @empty X _ _ =>
    have := (SmallMV.empty (X := X) (d := n-1)).vanishing A n (by omega)
    infer_instance
  | unit =>
    obtain rfl|ne := eq_or_ne n 0
    · exact isNoetherian_of_linearEquiv (constEquiv Unit A R)
    · have := cohom_subsingleton_unit (A := A) ne
      infer_instance
  | homotopyEquiv _ e ih =>
    exact isNoetherian_of_injective ((pull A e.toFun).HLinear (pull_linear R _) n)
      (pull_qiso_equiv e n).1
  | @cover X _ U V hU hV h _ _ _ i j k =>
    refine noeth_exact R ((fiber.les (pull A (Test.cmVal V))).mid n) fiber.linear_π.H_smul
      (pull_linear R _).H_smul ?_ (j _)
    have := noeth_rel R A (.inclusion (inter_subset_left (t := V))) n (i n) (k _)
    exact isNoetherian_of_injective
      (Hom.HLinear _ (relPull_linear R _ _ _ _ _) n)
      (relPull_inter U V (by rwa [hU.interior_eq,hV.interior_eq]) n).1

variable [IsNoetherianRing R] [Module.Finite R A]

theorem finite (h : MVFinite X) (n : ℤ) : Module.Finite R (cohom A X n) := by
  have := h.isNoetherian R A n
  infer_instance

theorem finite_rel (u : C(Y, X)) (hx : MVFinite X) (hy : MVFinite Y) (n : ℤ) :
    Module.Finite R (relCohom A u n) := by
  have := noeth_rel R A u n (hx.isNoetherian R A n) (hy.isNoetherian R A _)
  infer_instance

end

section

variable {R S A B : Type} [CommRing R] [CommRing S]
  [AddCommGroup A] [AddCommGroup B] [Module R A] [Module S B]
  {σ : R →+* S} (flat : σ.Flat) (φ : A →+ B) (bc : IsBC σ φ)
include flat bc

theorem hbc_post (h : MVFinite X) : (post X φ).HBC σ := by
  induction h with
  | @empty X _ _ =>
    exact Hom.hbc_of_acyclic (post_semilinear φ σ bc.map_smul)
      (fun n => (SmallMV.empty (d := n-1)).vanishing A n (by omega))
      (fun n => (SmallMV.empty (d := n-1)).vanishing B n (by omega))
  | unit =>
    refine ⟨post_semilinear φ σ bc.map_smul, fun n => ?_⟩
    obtain rfl|ne := eq_or_ne n 0
    · exact bc.of_equiv_square (constEquiv Unit A R) (constEquiv Unit B S)
        fun x => (post_constClass φ x).symm
    · have := cohom_subsingleton_unit (A := A) ne
      have := cohom_subsingleton_unit (A := B) ne
      exact IsBC.of_subsingleton σ _
  | homotopyEquiv _ e ih =>
    exact (Hom.hbc_iff_square (post_semilinear φ σ bc.map_smul) ih.semi
      (pull_linear R _) (pull_linear S _) (pull_qiso_equiv e) (pull_qiso_equiv e)
      (post_pull φ _).symm).mpr ih
  | @cover X _ U V hU hV h _ _ _ i j k =>
    let u := Test.cmVal V
    refine (fiber.maps _ _ (post_pull φ u).symm).mid_hbc flat fiber.linear_les fiber.linear_les
      ?_ (post_semilinear φ σ bc.map_smul) j
    let v := ContinuousMap.inclusion (inter_subset_left (s := U) (t := V))
    have hv : (relPost v φ).HBC σ := fiber.hbc_map _ flat i k
    have eq : interior U ∪ interior V = univ := by rwa [hU.interior_eq,hV.interior_eq]
    exact (Hom.hbc_iff_square (relPost_semilinear u φ σ bc.map_smul) hv.semi
      (relPull_linear R _ _ _ _ _) (relPull_linear S _ _ _ _ _)
      (relPull_inter U V eq) (relPull_inter U V eq)
      (relPost_relPull _ _ _ _ _ φ).symm).mpr hv

theorem hbc_relPost (u : C(Y, X)) (hx : MVFinite X) (hy : MVFinite Y) :
    (relPost u φ).HBC σ :=
  fiber.hbc_map _ flat (hx.hbc_post flat φ bc) (hy.hbc_post flat φ bc)

end

lemma hbc {R S : Type} [CommRing R] [CommRing S]
    (h : MVFinite X) {σ : R →+* S} (flat : σ.Flat) :
    (post X σ.toAddMonoidHom).HBC σ :=
  h.hbc_post flat _ (.ringHom σ)

end MVFinite

end OAI.NumberTheory.Transcendence.Betti
