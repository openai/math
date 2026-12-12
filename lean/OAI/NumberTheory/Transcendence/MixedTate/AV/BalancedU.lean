module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.AVUVE
public import OAI.NumberTheory.Transcendence.Geo.An.ChowSpec
public import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.MixedTate.AV.HomProof
import OAI.NumberTheory.Transcendence.MixedTate.AV.CodeChow
import OAI.NumberTheory.Transcendence.MixedTate.AV.MatrixHom
import OAI.NumberTheory.Transcendence.MixedTate.AV.GeomProof

/-!
# Universality from comparison

Over an abelian variety: if the comparison is bijective for a vector
extension, then it is the universal one. Construct the homomorphisms
on Lie by periods, integrate, algebraize by Chow applied over the AV,
and descend by uniqueness.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open Analytic

variable [ExpTheory] [AlgebraizeMap]

local notation "ic" => Sp.pt (RingHom.id ℂ)

section

variable {A E F V W : AGp (Sp ℂ)} {i : V ⟶ E} {p : E ⟶ A} {j : W ⟶ F} {q : F ⟶ A}

/-- Equivariant holomorphic homomorphisms are algebraic. -/
lemma algebraize_extension (hE : Extension i p) (hF : Extension j q)
    (hA : A.AbVar) [IsAffine W.alg.X]
    (u : E.pt ic →+ F.pt ic) (hu : ∀ y, HolAt u y)
    (hp : ∀ y, q.pt ic (u y) = p.pt ic y)
    (g : V ⟶ W) (hg : ∀ v, u (i.pt ic v) = j.pt ic (g.pt ic v)) :
    ∃ f : E ⟶ F, f.pt ic = u := by
  obtain ⟨c,⟨r⟩⟩ := hE.exists_code
  obtain ⟨d,⟨r'⟩⟩ := hF.exists_code
  let a (x : A.alg.pt ic) := r'.val (u (r.pt ((A.rawEquiv ic).symm x) 0))
  have eq (x : A.pt ic) (v : V.pt ic) :
      a (A.rawEquiv _ x) = r'.val (u (r.pt x v)) - g.pt ic v := by
    have e : r.pt x v = r.pt x 0 + i.pt ic v := by simp
    rw [e,map_add,hg,r'.act]
    simp [a]
  have hol (x) : (d - c.push g).HolLift id a x := by
    obtain ⟨t,ht⟩ := r.zlt.exists_holLift (regAt_id (x := x))
    let y (z) := r.pt ((A.rawEquiv ic).symm z) (t z)
    have hy : HolAt y x := r.holLift_iff.mp (by simpa)
    have l : d.HolLift id (fun z => r'.val (u (y z))) x := by
      simpa [hp,y] using! r'.holLift ((hu _).fun_comp hy)
    apply (l.sub (ht.push g)).congr .rfl
    exact .of_forall fun z => by simpa [y] using (eq ((A.rawEquiv ic).symm z) (t z)).symm
  have := hA.smooth
  have := hA.projective
  obtain ⟨b,hb,ha⟩ := (r'.zlt.sub (r.zlt.push g)).algebraize hol
  obtain ⟨f,hf⟩ := r'.exists_lift_pt p.alg
    (b := b.pull p.alg + r.t.push g) (by simp [hb,r.sec])
  have e (y : E.pt ic) : act E F f ic y = u y := by
    have e := eq (p.pt ic y) (r.val y)
    rw [r.pt_eta] at e
    rw [act,hf]
    apply r'.ext_pt
    · simp [hp]
    · simp [ha,e]; exact sub_add_cancel ..
  exact ⟨ofAlg E F f (isAdditive_of_complex ic (by simp [e])), AddMonoidHom.ext e⟩

end

omit [AlgebraizeMap] in
lemma balanced_lie_maps {S : Scheme.{0}} {A : AGp S} {E : A.VecExt} {s : S.pt ℂ}
    (h : E.total.Balanced s) (F : A.VecExt) :
    ∃ (l : E.total.Lie s →ₗ[ℂ] F.total.Lie s) (k : E.ker.Lie s →ₗ[ℂ] F.ker.Lie s),
      (∀ v, F.p.d s (l v) = E.p.d s v) ∧
      (∀ v, l (E.i.d s v) = F.i.d s (k v)) ∧
      ∀ v ∈ E.total.lattice s, l v ∈ F.total.lattice s := by
  let l := IsBaseChange.lift h ((F.total.lattice s).subtype ∘ₗ
    (F.liftZ s).toLinearMap ∘ₗ E.p.dZ s)
  have eq (v : E.total.lattice s) : l v.val = F.liftZ s (E.p.dZ s v) :=
    IsBaseChange.lift_eq h _ v
  have lp : F.p.d s ∘ₗ l = E.p.d s := by
    apply IsBaseChange.algHom_ext h
    intro v; simp [eq]
  obtain ⟨k,hk⟩ := (F.i.d s).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (F.seq.inj_d s))
  refine ⟨l,k ∘ₗ l ∘ₗ E.i.d s,LinearMap.congr_fun lp,?_, fun v hv =>
    (eq ⟨v,hv⟩).symm ▸ (F.liftZ s (E.p.dZ s ⟨v,hv⟩)).property⟩
  intro v
  obtain ⟨w,hw⟩ := (F.seq.exact_d s _).mp ((LinearMap.congr_fun lp _).trans (E.seq.zero_d v))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hw, ← LinearMap.comp_apply _ _ w,hk]
  rfl

namespace VecExt

variable {k K : Type} [Field k] [Field K] {A : AGp (Sp k)} {E : A.VecExt}

omit [ExpTheory] [AlgebraizeMap] in
lemma desc_universal [CharZero k] [IsAlgClosed K] (u : Sp K ⟶ Sp k)
    (h : (E.baseChange u).Universal) : E.Universal := by
  intro F
  let a := A.cart u
  let b := E.total.cart u
  let c := F.total.cart u
  obtain ⟨f,hf,uniq⟩ :
      ∃! f, f ≫ c.liftMap a F.p = b.liftMap a E.p := h (F.baseChange u)
  dsimp only at uniq
  obtain ⟨g,hg⟩ := b.exists_liftMap_eq_galois c f (fun σ e => uniq _ (by
    have t := ((c.comm_liftMap a F.p).twist σ e).liftMap_eq
    rw [← t,Cart.liftMap_comp,hf]
    exact ((b.comm_liftMap a E.p).twist σ e).liftMap_eq))
  refine ⟨g,b.liftMap_injective_field a ?_, fun g' hg' => b.liftMap_injective_field c ?_⟩
  · rw [← b.liftMap_comp c, hg,hf]
  · change g' ≫ F.p = E.p at hg'
    rw [hg]
    exact uniq _ (by rw [Cart.liftMap_comp,hg'])

omit [AlgebraizeMap] in
lemma hom_ext_balanced {G : AGp (Sp k)} (hG : G.Good) {s : (Sp k).pt ℂ} (h : G.Balanced s)
    (F : A.VecExt) {f g : G ⟶ F.total} (e : f ≫ F.p = g ≫ F.p) : f = g := by
  apply hG.d_injective s
  apply IsBaseChange.algHom_ext h
  intro v
  apply F.lift_unique
  · rw [← LinearMap.comp_apply,← LinearMap.comp_apply,← d_comp,← d_comp,e]
  · rw [← pt_exp, ← pt_exp]; simp

lemma universal_of_balanced_complex {A : AGp (Sp ℂ)} (hA : A.AbVar) {E : A.VecExt}
    (h : E.total.Balanced ic) : E.Universal := by
  have := GeometryTheory.assemblyStep
  intro F
  have hE := E.good hA.toGood
  obtain ⟨l,k,lp,li,lper⟩ := balanced_lie_maps h F
  obtain ⟨u,hu,he⟩ := exists_hom_exp (hE.exp_surjective ic) l lper
  obtain ⟨g,rfl⟩ := E.vector.surjective_hom_d F.vector k
  have hp (x) : F.p.pt ic (u x) = E.p.pt ic x := by
    obtain ⟨v,rfl⟩ := hE.exp_surjective ic x
    rw [he,pt_exp,pt_exp,lp]
  have := F.vector.affine
  obtain ⟨f,rfl⟩ := algebraize_extension E.seq F.seq hA u hu hp g (fun x => by
    obtain ⟨v,rfl⟩ := (E.vector.exp_bijective ic).2 x
    rw [pt_exp,he,li,pt_exp,pt_exp])
  refine existsUnique_of_exists_of_unique ⟨f,hE.d_injective ic ?_⟩
    (fun _ _ e e' => hom_ext_balanced hE h F (e.trans e'.symm))
  change (f ≫ F.p).d _ = _
  rw [d_comp,d_eq_of_exp f l he]
  exact LinearMap.ext lp

theorem universal_of_balanced_av (hA : A.AbVar) {s : (Sp k).pt ℂ} (h : E.total.Balanced s) :
    E.Universal := by
  have := s.toRingHom.charZero
  apply desc_universal s.hom
  apply universal_of_balanced_complex (hA.baseChange _)
  exact ((E.total.cart s.hom).balanced_iff s.pt_hom_id).mpr h

end VecExt
end OAI.NumberTheory.Transcendence.AGp
