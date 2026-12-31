module

public import OAI.NumberTheory.Langlands.Vector
public import OAI.NumberTheory.Langlands.AG.WP.Off

import OAI.NumberTheory.Langlands.GrassChart

/-! # The contraction away from axes -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.DirSpace
open AG

variable {k : Type} [Field k] {X : Space k} {ι : Type}
    (w : WP.Weights ι) {E : ι → QC X} {A : CommAlgCat.{0} k}

abbrev Directions (E : ι → QC X) (x : X A) :=
  ∀ i, QuotientPoint A ((E i).obj x) 1

def mk (x : X A) (d : Directions E x) : DirSpace E A :=
  ⟨x,fun i => ⟨x,d i⟩,fun _ => rfl⟩

lemma exists_mk (p : DirSpace E A) :
    ∃ d, mk p.base d = p := by
  have h (i : ι) (x : X A) (y : ProjB (E i) A) (e : y.base = x) :
      ∃ d, Grass.Point.mk x d = y := by
    subst x; exact ⟨_,rfl⟩
  choose d hd using fun i => h i p.base (p.val i) (p.over i)
  exact ⟨d, Space.WidePoint.ext rfl (funext hd)⟩

lemma exists_mk' (p : DirSpace E A) :
    ∃ x d, mk x d = p := ⟨_, exists_mk p⟩

private lemma heq {M N : QC X} (h : M = N) (x : X A) (v) :
    HEq ((eqToIso h).hom.app x v) v := by cases h; rfl

lemma q_mk (x : X A) (d : Directions E x) (i) (a : (E i).obj x) :
    (q E i).app (mk x d) a = (d i).kernel.mkQ a := by
  have : (twist E i).hom.app (mk x d) a = a := eq_of_heq (heq _ _ _)
  erw [q, QC.comp_app, this]
  rfl

variable (E)

abbrev contractAff : WP.aff (flares E) ⟶ WP.aff E :=
  (resolution E).affMap w

abbrev contractOff : (WP.off (flares E)).space ⟶ (WP.off E).space :=
  WP.Arrow.offMap w (surjective_q E)

variable {E}

lemma contractAff_v (p : WP.aff (flares E) A) (i a) :
    ((contractAff w E).app p).val.2.v i a =
      p.val.2.v i ((q E i).app p.val.1 a) :=
  WP.Arrow.aff_linear w _ p i a

lemma contractAff_mk (x : X A) (d : Directions E x) (v) :
    (contractAff w E).app (WP.affMk (mk x d) v) =
      WP.affMk x fun i => (v i).comp (d i).kernel.mkQ := by
  refine (WP.affMk_eta ((contractAff w E).app _)).symm.trans ?_
  refine congrArg (WP.affMk x) (funext fun i => ?_)
  refine LinearMap.ext fun a => (contractAff_v w (WP.affMk (mk x d) v) i a).trans ?_
  exact congrArg (v i) (q_mk x d i a)

lemma exists_contractAff_mk (p : WP.aff (flares E) A) :
    ∃ x d v, WP.affMk (mk x d) v = p := by
  rcases p with ⟨⟨y,z⟩,h⟩
  obtain ⟨x,d,rfl⟩ := exists_mk' y
  exact ⟨x,d,z.v,WP.affMk_eta (E := flares E) ⟨⟨_,z⟩,h⟩⟩

private lemma affInj (x : X A) {v v'}
    (e : WP.affMk (E := E) x v = WP.affMk x v') : v = v' :=
  congrArg (·.v) (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val e)).2)

lemma preimage_unique (x : X A) (v : ∀ i, (E i).obj x →ₗ[A] A)
    (h : ∀ i, Function.Surjective (v i)) :
    ∃! p, (contractAff w E).app p = WP.affMk x v := by
  let e (i) := (v i).quotKerEquivOfSurjective (h i)
  let d : Directions E x := fun i =>
    ⟨(v i).ker, (HasRank.self A).equiv (e i).symm⟩
  refine ⟨WP.affMk (mk x d) (fun i => (e i).toLinearMap),
    (contractAff_mk w x d _).trans ?_, ?_⟩
  · exact congrArg (WP.affMk x) (funext fun i => LinearMap.ext fun _ => rfl)
  intro p hp
  obtain ⟨y,d',u,rfl⟩ := exists_contractAff_mk p
  have hp' := (contractAff_mk w y d' u).symm.trans hp
  have : y = x := congrArg (·.val.1) hp'
  subst y
  have hv (i) := congrFun (affInj _ hp') i
  have : d' = d := by
    refine funext fun i => QuotientPoint.eq_of_le (fun a ha => ?_)
    have hz : (d' i).kernel.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ha
    refine LinearMap.mem_ker.mpr ((LinearMap.congr_fun (hv i) a).symm.trans ?_)
    exact (congrArg (u i) hz).trans (map_zero _)
  subst d'
  refine congrArg (WP.affMk _) (funext fun i => LinearMap.ext fun b => ?_)
  obtain ⟨a,rfl⟩ := (d i).kernel.mkQ_surjective b
  exact LinearMap.congr_fun (hv i) a

instance : IsIso (contractOff w E) := by
  refine (Space.isIso_iff_bijective _).mpr fun A => ?_
  have H (p : (WP.off E).space A) :
      ∃! q, (contractAff w E).app q = p.val := by
    have h := preimage_unique w p.val.val.1 p.val.val.2.v
      ((WP.mem_off _).mp p.property)
    rwa [WP.affMk_eta] at h
  constructor
  · intro p q h
    exact Subtype.ext ((H _).unique (congrArg Subtype.val h) rfl)
  · intro p
    obtain ⟨q,h⟩ := (H p).exists
    exact ⟨⟨q,(WP.Arrow.mem_off_affMap w _ _).mp (h.symm ▸ p.property)⟩,Subtype.ext h⟩

variable [Fintype ι] (E)

lemma aff_pb :
    IsPullback (contractAff w E) (WP.affι w (flares E))
      (WP.affι w E) (contract w E) :=
  (resolution E).aff_pb w

lemma off_pb :
    IsPullback (contractOff w E) (WP.offι w (flares E))
      (WP.offι w E) (contract w E) :=
  WP.Arrow.off_pb w _

end OAI.NumberTheory.Langlands.LatticeModifications.DirSpace
