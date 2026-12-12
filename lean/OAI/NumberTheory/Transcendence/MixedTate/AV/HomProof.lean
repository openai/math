module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.HomDesc
public import OAI.NumberTheory.Transcendence.Geo.An.ChowSpec
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom

/-!
# Homomorphism theorem for abelian varieties
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open Analytic

variable [ExpTheory]

section

variable {S T : Scheme.{0}} {G : AGp S} {H : AGp T} {s : S.pt ℂ} {t : T.pt ℂ}

/-- Integrate a Lie morphism respecting lattices to a holomorphic hom. -/
lemma exists_hom_exp (hG : Function.Surjective (G.exp s))
    (l : G.Lie s →ₗ[ℂ] H.Lie t)
    (hl : ∀ v ∈ G.lattice s, l v ∈ H.lattice t) :
    ∃ f : G.pt s →+ H.pt t, (∀ x, HolAt f x) ∧
      ∀ v, f (G.exp s v) = H.exp t (l v) := by
  let g (x) := H.exp t (l ((hG x).choose))
  have e v : g (G.exp s v) = H.exp t (l v) := by
    apply exp_eq_exp.mpr
    rw [← map_sub]
    exact hl _ (exp_eq_exp.mp (hG _).choose_spec)
  have hadd (x y) : g (x+y) = g x + g y := by
    obtain ⟨v,rfl⟩ := hG x; obtain ⟨w,rfl⟩ := hG y
    rw [← map_add,e,e,e,map_add,map_add]
  refine ⟨.mk' g hadd, fun x => ?_, e⟩
  obtain ⟨v,rfl⟩ := hG x
  apply regAt_comp_exp_iff.mp
  simp [e]
  change HolAt (fun w => H.exp t (l.toContinuousLinearMap w)) v
  fun_prop

end

lemma d_eq_of_exp {S : Scheme.{0}} {G H : AGp S} {s : S.pt ℂ}
    (f : G ⟶ H) (l : G.Lie s →ₗ[ℂ] H.Lie s)
    (h : ∀ v, f.pt s (G.exp s v) = H.exp s (l v)) :
    f.d s = l :=
  LinearMap.ext fun v => eq_of_exp_inv_nat fun n _ => by
    rw [← map_smul, ← map_smul, ← pt_exp, h]

section
variable {k : Type} [Field k] {G H : AGp (Sp k)} (q : (Sp k).pt ℂ)

include q in
lemma reduced_complex (G : AGp (Sp k)) : AlgebraicGeometry.IsReduced G.alg.X :=
  have := q.toRingHom.charZero
  have := ExpTheory.cartier G
  Smooth.isReduced G.alg.π

lemma act_ext_complex {f g : G.alg ⟶ H.alg}
    (h : ∀ x, act G H f q x = act G H g q x) : f = g := by
  have := reduced_complex q G
  apply SFT.Hom.ext_geom q
  intro x
  obtain ⟨x,rfl⟩ := (G.rawEquiv q).surjective x
  exact congrArg (H.rawEquiv q) (h x)

lemma isAdditive_of_complex {f : G.alg ⟶ H.alg}
    (h : ∀ x y, act G H f q (x+y) = act G H f q x + act G H f q y) :
    IsAdditive G H f := by
  have : AlgebraicGeometry.IsReduced (G.alg.prod G.alg).X := reduced_complex q (G.prod G)
  apply (isAdditive_iff ..).mpr
  apply SFT.Hom.ext_geom q
  intro z
  obtain ⟨x,hx⟩ := (G.rawEquiv q).surjective ((SFT.fst _ _).pt z)
  obtain ⟨y,hy⟩ := (G.rawEquiv q).surjective ((SFT.snd _ _).pt z)
  rw [← SFT.pairPt_fst_snd z, ← hx, ← hy]
  simpa [act,run] using congrArg (H.rawEquiv q) (h x y)

end

variable [AlgebraizeMap]

local notation "ι" => Sp.pt (RingHom.id ℂ)

omit [ExpTheory] in
lemma algebraize_complex {X Y : SFT (Sp ℂ)}
    [IsProjective X.π] [Smooth X.π] [IsQuasiProjective Y.π]
    (u : X.pt ι → Y.pt ι) (hu : ∀ x, HolAt u x) :
    ∃ f : X ⟶ Y, ∀ x, f.pt x = u x := by
  obtain ⟨f,w,h⟩ := AlgebraizeMap.exists_complex u hu
  exact ⟨⟨f,w⟩, congrFun h⟩

variable {A B : AGp (Sp ℂ)}

lemma exists_hom_complex
    [IsProjective A.alg.π] [IsQuasiProjective B.alg.π]
    (u : A.pt ι →+ B.pt ι) (hu : ∀ x, HolAt u x) :
    ∃ f : A ⟶ B, f.pt ι = u := by
  have := ExpTheory.cartier A
  obtain ⟨f,h⟩ := algebraize_complex
    (fun x => B.rawEquiv ι (u ((A.rawEquiv ι).symm x)))
    (fun x => (regAt_rawEquiv _).comp ((hu _).comp (regAt_rawEquiv_symm _)))
  have e (x) : act A B f ι x = u x := (B.rawEquiv ι).injective (by simp [act,raw_run,h])
  exact ⟨ofAlg A B f (isAdditive_of_complex ι (by simp [e])), AddMonoidHom.ext e⟩

lemma exists_hom_of_lattice_complex
    (hA : A.AbVar) [IsQuasiProjective B.alg.π]
    (l : A.Lie ι →ₗ[ℂ] B.Lie ι)
    (hl : ∀ v ∈ A.lattice ι, l v ∈ B.lattice ι) :
    ∃ f : A ⟶ B, f.d ι = l := by
  obtain ⟨u,hu,he⟩ := exists_hom_exp (hA.exp_surjective ι) l hl
  have := hA.projective
  obtain ⟨f,rfl⟩ := exists_hom_complex u hu
  exact ⟨f, d_eq_of_exp f l he⟩

theorem HomTheory.assemblyStep : HomTheory where
  full hA hB l hl := full_of_complex
    (fun {_ B} ha hb =>
      have := hb.projective
      have := IsProjective.isQuasiProjective B.alg.π
      exists_hom_of_lattice_complex ha)
    hA hB l hl (.inl inferInstance)

end OAI.NumberTheory.Transcendence.AGp
