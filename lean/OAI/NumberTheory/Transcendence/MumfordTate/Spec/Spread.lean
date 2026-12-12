module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Panorama
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.NFBase
import OAI.NumberTheory.Transcendence.Geo.Betti.PurePieces
import OAI.NumberTheory.Transcendence.Geo.Point.Countable
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameMat

/-!
# Rational case by spreading finite lists simultaneously
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Groups Matrix Cell Curves View
open AlgebraicGeometry CategoryTheory

variable [Basics]

section Pieces
variable {K : Type} [Field K] (s : K →+* ℂ)

private def Objects (Y : SchFT K) (i : ℤ) : RSys.Pred ⊤ (LI s) :=
  fun {n} _ _ X => ∃ a : (single Y).Frames s i n, X = a.lens

private def Uniform : RSys.Pred ⊤ (LI s) :=
  fun {_} _ _ X => ∃ Y i, UniformFamily Y ∧ Objects s Y i X


private theorem uniform : Generated s ≤ (Uniform s).Generate := by
  classical
  have tc := (Uniform s).tensorClosed_generate
  refine RSys.Pred.generate_le ?_ tc
  rintro n _ _ _ ⟨X, hs, hp, i, a, rfl⟩
  obtain ⟨ι, _, Y, f, -, _, smooth, dim, det⟩ := Betti.exists_pure_pieces X
  let := Fintype.ofFinite ι
  have hu (j) : UniformFamily (Y j) :=
    ⟨smooth j, by rw [← (f j).over]; apply IsProjective.comp_isClosedImmersion, dim j⟩
  choose m bm using fun j => Frames.Existence.fin (single (Y j)) s i
  let b j := (bm j).some
  let F := fun j => pullMat s (singleMap (f j)) a.b (b j).b
  refine tc.mono (tc.iSum (X := fun j => (b j).lens)
    (fun j => .of ⟨_, _, hu j, _, rfl⟩)) (f := blockRows F)
    (RSys.isHom_blockRows_iff.mpr (fun _ => lens_pull ..)) ?_
  intro x y he
  obtain ⟨x, rfl⟩ := a.bcBasis.equivFun.surjective x
  obtain ⟨y, rfl⟩ := a.bcBasis.equivFun.surjective y
  apply congrArg
  apply (singleB _ _ _ _).injective
  apply (det _ ℂ i).1
  funext j
  beta_reduce
  rw [← singleB_pullB, ← singleB_pullB]
  apply congrArg
  apply (b j).bcBasis.equivFun.injective
  have eq := LinearMap.toMatrix_mulVec_repr a.bcBasis (b j).bcBasis
    (pullB _ ℂ i (singleMap (f j)))
  refine (eq x).symm.trans (Eq.trans ?_ (eq y))
  rw [← Frames.pull_eq_toMatrix]
  change F j *ᵥ a.bcBasis.equivFun x = F j *ᵥ a.bcBasis.equivFun y
  rw [← blockOut_blockRows F j, ← mulVec_mulVec, ← mulVec_mulVec, he]


private abbrev Index (K : Type) [Field K] :=
  {c : Skeleton (SchFT K) // UniformFamily ((fromSkeleton _).obj c)} × ℤ

private noncomputable abbrev shown (c : Index K) : SchFT K := (fromSkeleton _).obj c.1.1

private def Pick (c : Index K) := Objects s (shown c) c.2

private def Mark : RSys.Pred ⊤ (LI s) := fun {_} _ _ X => ∃ c, Pick s c X

private lemma mark : Generated s ≤ (Mark s).Generate := by
  have tc := (Mark s).tensorClosed_generate
  refine (uniform s).trans (RSys.Pred.generate_le ?_ tc)
  rintro _ _ _ _ ⟨Y, i, h, a, rfl⟩
  let e := fromSkeletonToSkeletonIso Y
  let c : Index K := (⟨toSkeleton Y, h.cart (SFT.Cart.ofIso e)⟩, i)
  obtain ⟨_, ⟨b⟩⟩ := Frames.Existence.fin (single (shown c)) s i
  refine tc.subquotient (B := b.lens) (.of ⟨c, b, rfl⟩) (lens_sq b a (singleMap e.inv) ?_)
  intro x
  refine ⟨pullB _ _ _ (singleMap e.hom) x, ?_⟩
  rw [← LinearMap.comp_apply, ← pullS_comp, ← singleMap_comp, e.inv_hom_id]
  simp

end Pieces

variable {r : ℕ} [Profiles] [NFBase] (hp : Panorama)

private abbrev Tape (r : ℕ) := Σ n : ℕ, Fin n → Index (FracPol r)

include hp in
private lemma finite_spread (t : Tape r) :
    ∃ p, Most p ∧ ∀ s : FracPol r →+* ℂ,
      ∃ (d : FI) (Z : Lens s d), Bounds Z (p (point s)) ∧
        ∀ j, Pick s (t.2 j) ≤ Z.Principal := by
  rcases t with ⟨n,t⟩
  obtain ⟨c, hc⟩ := Chart.exists_models (fun j => shown (t j)) (fun j => (t j).1.2)
  choose Y hy fy using hc
  obtain ⟨S, hS⟩ := Profiles.scene c
  have ht (j) : ∃ (d : FI) (T : S.view.Pan d), S.Models (Y j) (t j).2 T := by
    obtain ⟨m, _, _, T, h⟩ := hS.family (hy j) (t j).2
    exact ⟨FI.of m, T, h⟩
  choose d T ht' using ht
  have test : SceneTest (RSys.iSum T) := by
    intro x γ K _ _ s φ e
    apply NFBase.compared s
    refine (Primitive s).tensorClosed_generate.iSum
      (X := fun j => specialize (T j) γ (S.dec γ s φ e)) (fun j => ?_)
    obtain ⟨a, ha⟩ := (ht' j).fiber γ s φ e ((Y j).cart (Sp.map φ))
    have hu := (hy j).cart ((Y j).cart (Sp.map φ))
    exact .of ⟨_, hu.smooth, hu.projective, _, a, ha.symm⟩
  obtain ⟨p, hm, hb⟩ := hp S hS.toGoodGroup d T (fun j => ⟨_, (ht' j).pure⟩) test
  refine ⟨p, hm, fun s => ?_⟩
  let γ : πpath c.a (c.gener s) := .mk (PathConnectedSpace.somePath ..)
  refine ⟨FI.of (Σ j, d j), RSys.iSum (fun j => focus (T j) s γ), hb s γ, ?_⟩
  rintro j _ _ _ _ ⟨a, rfl⟩
  obtain ⟨b, he⟩ := (ht' j).fiber γ s c.gen (c.ev_gener s).symm (fy j).some
  have g := (lens_sq_change b a).generatedBy
  rw [he] at g
  exact g.trans (RSys.generatedBy_iSum (fun j => focus (T j) s γ) j)

include hp in
public theorem RationalCase.assemblyStep : RationalCase where
  proc r := by
    have : Algebra.EssFiniteType ℚ (FracPol r) := by
      have := Algebra.EssFiniteType.of_isLocalization (FracPol r)
        (nonZeroDivisors (MvPolynomial (Fin r) ℚ))
      exact .comp ℚ (MvPolynomial (Fin r) ℚ) _
    have := countable_K (FracPol r)
    choose p hm hb using (finite_spread (r := r) hp)
    refine ⟨_, Most.all hm, ?_⟩
    intro s n _ _ X hx
    obtain ⟨ι, d, T, hT, gen⟩ := RSys.Pred.generate_iff_iSum.mp (mark s _ _ _ _ hx)
    choose c hc using hT
    let e := (Fintype.equivFin ι).symm
    let t : Tape r := ⟨_, c ∘ e⟩
    obtain ⟨_, Z, hz, hle⟩ := hb t s
    refine (hz.imp (fun h => h t)).of_gen (gen.trans (.iSum (fun j => ?_)))
    obtain ⟨j, rfl⟩ := e.surjective j
    exact hle j _ _ _ _ (hc (e j))

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
