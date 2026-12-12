module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XClosed
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Forget
public import OAI.NumberTheory.Transcendence.Geo.Log.Naive
public import OAI.NumberTheory.Transcendence.Geo.Log.RawForms
import OAI.NumberTheory.Transcendence.Geo.Log.RingForms
import OAI.NumberTheory.Transcendence.Geo.Point.AChart

/-!
# Invariant differentials as global forms

The affine invariant differentials give actual global sections in the
de Rham complex. This construction is linear, natural in group morphisms,
and in characteristic distinct from 2 it gives closed forms.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open Module Opposite Geo

variable {k : Type} [Field k]

namespace Invariant

variable (G : AGp (Sp k))

/-- Ordinary forms via trivial log structures on the group. -/
abbrev fam := (LogFam.ofSFT (Sp k)).obj G.alg

/-- Local ring as a k-algebra. -/
abbrev Stalk (x : G.alg.X) := G.alg.X.Os x

@[implicit_reducible]
def stalkAlgebra (x : G.alg.X) : Algebra k (Stalk G x) :=
  (G.alg.π.pt (G.alg.X.ptOs x)).toRingHom.toAlgebra

attribute [local instance] stalkAlgebra

abbrev stalk (x : G.alg.X) := (fam G).diff.stalk x

def stalkPt (x : G.alg.X) : G.pt (s k (Stalk G x)) :=
  G.mkPt (G.alg.X.ptOs x) (Sp.pt_toRingHom _).symm

@[simp] lemma val_stalkPt (x : G.alg.X) : (stalkPt G x).val = G.alg.X.ptOs x := rfl

lemma algebraMap_stalk (x : G.alg.X) (a : k) :
    algebraMap k (Stalk G x) a = G.alg.π.spCoord a x :=
  (Scheme.Hom.spCoord_apply ..).symm

lemma stalkRel (x : G.alg.X) : Relative (A := Stalk G x) k (stalk G x) := by
  intro a
  rw [algebraMap_stalk, Scheme.Hom.spCoord_def]
  exact Diff.rel_dx _ _

def raw (ℓ : Dual k G.ratLie) : (fam G).raw :=
  fun x => (stalkRel G x).invariant ℓ (stalkPt G x)

lemma raw_apply (ℓ : Dual k G.ratLie) (x : G.alg.X) :
    raw G ℓ x = (stalkRel G x).invariant ℓ (stalkPt G x) := rfl

lemma raw_deg (ℓ : Dual k G.ratLie) : raw G ℓ ∈ (fam G).raw.deg 1 :=
  fun x => (stalk G x).ι_mem _

lemma raw_reg (ℓ : Dual k G.ratLie) : (fam G).RawRegOn Set.univ (raw G ℓ) := by
  intro x _
  obtain ⟨U,hU,hx,-⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : G.alg.X.Opens) from trivial)
  suffices (fam G).RawRegOn (↑U : Set G.alg.X) (raw G ℓ) from this hx
  let A : Type := Γ(G.alg.X,U)
  let : Algebra k A := (G.alg.π.pt hU.genericPt).toRingHom.toAlgebra
  let p : G.pt (s k A) := G.mkPt hU.genericPt (Sp.pt_toRingHom _).symm
  let f (y : G.alg.X) (hy : (TopSite G.alg.X).ptOver U y) : A →+* Stalk G y :=
    (G.alg.X.𝒪.germ U y hy).comp (G.alg.X.secEquiv U).toRingHom
  have val (y hy) : p.val.map (f y hy) = (stalkPt G y).val := by
    obtain ⟨g,hg⟩ := hU.exists_map_generic (G.alg.X.ptOs y) fun z =>
      ((G.alg.X.ptOs y).specializes_support z).mem_open U.isOpen (by simpa using hy.down)
    have e : f y hy = g := by
      refine RingHom.ext fun a => (Scheme.secEquiv_apply G.alg.X a y hy).trans ?_
      have h := ((hU.generic_reads a).map g).eval
      rwa [hg, Scheme.pt.eval_ptOs, G.alg.X.rawOf_apply _ hy.down] at h
    rw [e]
    exact hg
  have hf (y hy) : (s k A).map (f y hy) = s k (Stalk G y) := by
    rw [← p.property, ← Scheme.pt.pt_map, val, pt.property]
  let c : (fam G).RingCoord U (algebraMap k A) :=
    { ring := (G.alg.X.secEquiv U).toRingHom
      const := fun a y hy => by
        change (stalk G y).dx (f y hy (algebraMap k A a)) = 0
        have e : (f y hy).comp (algebraMap k A) = algebraMap k (Stalk G y) := by
          simpa [s] using congrArg Scheme.pt.toRingHom (hf y hy)
        rw [← RingHom.comp_apply, e]
        exact stalkRel G y a }
  have h : Relative k (LogFam.rd (algebraMap k A)) := Diff.over_dx _ _
  refine Sheets.Good.regOn ((c.good (h.invariant ℓ p)).congr fun y hy => ?_)
  have he : G.map _ (hf y hy) p = stalkPt G y := pt.ext (by rw [val_map,val])
  rw [raw_apply, ← he]
  exact (h.invariant_map (stalkRel G y) (hf y hy) (c.allows y hy) ℓ p).symm

lemma rawVal_smul (i : ℤ) (a : k) (w : ((NΓ k).obj (op G.alg)).E i) (x : G.alg.X) :
    (fam G).rawVal i (a • w) x =
      (algebraMap k (Stalk G x) a) • (show (stalk G x).Forms from (fam G).rawVal i w x) := by
  rw [algebraMap_stalk]
  have e := congrFun ((fam G).rawVal_smul (LogSch.spScalars k) a w) x
  refine e.trans ?_
  rw [show G.alg.π = G.alg.π ≫ 𝟙 (Sp k) from (Category.comp_id _).symm, Scheme.Hom.comp_spCoord,
    Diff.smul_def]
  rfl

def chooseForm (ℓ : Dual k G.ratLie) : ((NΓ k).obj (op G.alg)).E 1 :=
  ((fam G).exists_rawVal _ (raw_deg G ℓ) (raw_reg G ℓ)).choose

lemma rawVal_chooseForm (ℓ : Dual k G.ratLie) :
    (fam G).rawVal 1 (chooseForm G ℓ) = raw G ℓ :=
  ((fam G).exists_rawVal _ (raw_deg G ℓ) (raw_reg G ℓ)).choose_spec

end Invariant

open Invariant
attribute [local instance] stalkAlgebra

variable (G : AGp (Sp k))

/-- Invariant differentials on a commutative algebraic group. -/
def invariantForm : Dual k G.ratLie →ₗ[k] ((NΓ k).obj (op G.alg)).E 1 where
  toFun := chooseForm G
  map_add' a b := by
    apply (fam G).rawVal_injective
    rw [map_add, rawVal_chooseForm, rawVal_chooseForm, rawVal_chooseForm]
    funext x
    simp [raw_apply, Relative.invariant, invariant_add_form]
  map_smul' c a := by
    apply (fam G).rawVal_injective
    funext x
    rw [rawVal_smul, rawVal_chooseForm, rawVal_chooseForm, raw_apply, raw_apply]
    unfold Relative.invariant
    rw [invariant_smul_form, ← IsScalarTower.algebraMap_smul (Stalk G x), map_smul, map_smul]
    rfl

lemma rawVal_invariantForm (ℓ : Dual k G.ratLie) :
    (fam G).rawVal 1 (G.invariantForm ℓ) = raw G ℓ :=
  rawVal_chooseForm G ℓ

lemma cycle_invariantForm [NeZero (2 : k)] (ℓ : Dual k G.ratLie) :
    ((NΓ k).obj (op G.alg)).Cycle (G.invariantForm ℓ) := by
  apply (fam G).rawVal_injective
  rw [map_zero]
  refine ((fam G).rawVal_d rfl _).trans ?_
  rw [rawVal_invariantForm]
  funext x
  refine (stalkRel G x).closed ?_ ℓ (stalkPt G x)
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : k))).map (algebraMap k (Stalk G x))

variable {G} {H : AGp (Sp k)}

lemma Invariant.raw_eval (ℓ : Dual k G.ratLie)
    {A : Type} [CommRing A] [Algebra k A] (p : G.pt (s k A))
    {x : G.alg.X} {f : Stalk G x →+* A} (hf : (G.alg.X.ptOs x).map f = p.val)
    {Q : Prelog A} {E : Diff Q}
    {φ : ((fam G).total.log.stalk x).Hom Q f} (allow : (stalk G x).Allows E φ)
    (h : Relative k E) :
    allow.map.f (raw G ℓ x) = h.invariant ℓ p := by
  have e : (s k (Stalk G x)).map f = s k A := by
    rw [← (stalkPt G x).property, ← Scheme.pt.pt_map, val_stalkPt, hf, p.property]
  have ep : G.map _ e (stalkPt G x) = p := pt.ext (by rw [val_map,val_stalkPt,hf])
  rw [raw_apply, ← (stalkRel G x).invariant_map h e allow, ep]

lemma map_invariantForm (g : G ⟶ H) (ℓ : Dual k H.ratLie) :
    ((NΓ k).map g.alg.op).f 1 (H.invariantForm ℓ) =
      G.invariantForm (ℓ.comp (g.d _)) := by
  apply (fam G).rawVal_injective
  let F : fam G ⟶ fam H := (LogFam.ofSFT (Sp k)).map g.alg
  refine (LogFam.rawVal_map F (H.invariantForm ℓ)).trans ?_
  rw [rawVal_invariantForm, rawVal_invariantForm]
  funext x
  rw [LogFam.Map.raw_apply, raw_apply G]
  have e : (H.alg.X.ptOs (g.alg.hom x)).map (g.alg.hom.mapOs x) =
      (g.pt _ (stalkPt G x)).val := by rw [← alg_val,val_stalkPt,Scheme.pt_ptOs]
  refine (raw_eval ℓ _ e (F.allows x) (stalkRel G x)).trans ?_
  unfold Relative.invariant
  rw [invariant_pt]

end OAI.NumberTheory.Transcendence.AGp
