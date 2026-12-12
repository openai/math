module

public import OAI.NumberTheory.Transcendence.Geo.Gauge.Complex
public import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.BettiSpec
import OAI.NumberTheory.Transcendence.Geo.Betti.PurePieces
import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Peel

/-!
# Gauge rigidity from pure dimension

Reduce rigidity for all cells to smooth affine pure dimensions.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence

open Cell

@[expose] public def PureRigidity : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s : K →+* ℂ) (g : BaseGauge s),
    g.chi ≠ 0 → ∀ (X : SchFT K) [IsAffine X.X] [Smooth X.π] (d : ℕ),
      (∀ x, X.π.rdim x = d) → ∀ (i : ℤ), Function.Injective (g.act (Cell.single X) i)

namespace GaugeRigidity

variable {K : Type} [Field K]

/-- In an exact sequence, an endomorphism is injective in the middle
provided it is on each side and the left is finite-dimensional. -/
lemma chase {U V W : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ U]
    (a : Module.End ℂ U) (b : Module.End ℂ V) (c : Module.End ℂ W)
    (f : U →ₗ[ℂ] V) (g : V →ₗ[ℂ] W)
    (he : Function.Exact f g) (hf : ∀ x, b (f x) = f (a x))
    (hg : ∀ x, c (g x) = g (b x)) (ha : Function.Injective a) (hc : Function.Injective c) :
    Function.Injective b := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
  have : g y = 0 := hc (by rw [hg,hy,map_zero,map_zero])
  obtain ⟨x,rfl⟩ := (he y).mp this
  rw [hf] at hy
  let S := LinearMap.ker f
  let t : S →ₗ[ℂ] S := a.restrict (by
    intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    rw [← hf,hz,map_zero])
  have ht : Function.Injective t :=
    fun _ _ h => Subtype.ext (ha (congrArg Subtype.val h))
  obtain ⟨w,hw⟩ := (LinearMap.injective_iff_surjective.mp ht) ⟨a x,hy⟩
  have hx : x = w := ha (congrArg Subtype.val hw.symm)
  rw [hx]
  exact w.prop

variable [HBFinite] {s : K →+* ℂ} (g : BaseGauge s)
variable {X Y : Cell (SchFT K)}

def Sound (X : Cell (SchFT K)) : Prop := ∀ i, Function.Injective (g.actB X i)

variable {g}

lemma Sound.ascend (f : X ⟶ Y) (i : ℤ) (hx : Function.Injective (g.actB X i))
    (hf : Function.Injective (pullB (Sp.pt s) ℂ i f)) :
    Function.Injective (g.actB Y i) :=
  fun _ _ h => hf (hx (by rw [g.actB_pull, g.actB_pull, h]))

lemma Sound.shift (hx : Sound g X) (t : ℤ) : Sound g (X.shift t) := by
  intro i x y h
  have e : t + (i-t) = i := by omega
  exact (X.shiftB (Sp.pt s) ℂ e).injective (hx _ (by rw [g.actB_shift,g.actB_shift,h]))

lemma Sound.cone (hx : Sound g X) (hy : Sound g Y) (f : X ⟶ Y) : Sound g (Cell.cone f) :=
  fun i => chase _ _ _ (pullB (Sp.pt s) ℂ i (πCone f)) (pullB (Sp.pt s) ℂ i (inCone f))
    ((coneShortExact _ f).exact_mid i) (g.actB_pull _) (g.actB_pull _) (hx.shift 1 i) (hy i)

lemma Sound.cell (A : Cell (SchFT K)) (h : ∀ j, Sound g (single (A.X j))) :
    Sound g A := by
  refine A.attachInduction (fun _ Z => Sound g (single Z)) ?_ ?_ ?_ h
  · intro i x y _
    let E := Cell.empty (SchFT K)
    have h₀ : 𝟙 E = 0 := by ext i; cases i
    obtain ⟨z,rfl⟩ := (pullS_bijective_of_isIso (SFT.anFunctor (Sp.pt s)) ℂ i (𝟙 E)).2 x
    obtain ⟨u,rfl⟩ := (pullS_bijective_of_isIso (SFT.anFunctor (Sp.pt s)) ℂ i (𝟙 E)).2 y
    rw [h₀]
    simp
  · exact fun _ _ ih _ _ h _ f => (h.shift _).cone ih f
  · exact fun e ih i => Sound.ascend e.hom i (ih i)
      (pullS_bijective_of_isIso (SFT.anFunctor (Sp.pt s)) ℂ i e.hom).1

open Refine

variable (g)

lemma affine (pureDim : PureRigidity) [CharZero K] (hg : g.chi ≠ 0)
    (Z : SchFT K) [Smooth Z.π] [IsAffine Z.X] :
    Sound g (single Z) := by
  obtain ⟨ι,_,Y,f,_,_,_,dim,pull⟩ := Betti.exists_pure_pieces Z
  intro i x y hxy
  apply (singleB (Sp.pt s) ℂ i Z).injective
  apply (pull (Sp.pt s) ℂ i).1
  funext d
  beta_reduce
  rw [←singleB_pullB,←singleB_pullB]
  obtain ⟨k,hk⟩ := dim d
  have := isAffine_of_isAffineHom (f d).hom
  have h := pureDim K s g hg _ k hk i
  have j := (g.actB_bijective_iff.mpr ⟨h,LinearMap.injective_iff_surjective.mp h⟩).1
  exact congrArg _ (j (by rw [g.actB_pull,g.actB_pull,hxy]))

lemma general [SmoothAffineResolution] (pureDim : PureRigidity)
    (hg : g.chi ≠ 0) (X : Cell (SchFT K)) : Sound g X := by
  have := (RingHom.charZero_iff s.injective).mpr inferInstance
  intro i
  obtain ⟨Y,f,_,_,hf⟩ := SmoothAffineResolution.resolve X i
  exact Sound.ascend f i (Sound.cell Y (fun _ => affine g pureDim hg _) i)
    (hf (Sp.pt s) ℂ i le_rfl).1

end GaugeRigidity

public theorem GaugeRigidity.assemblyStep [HBFinite] [Refine.SmoothAffineResolution]
    (h : PureRigidity) : GaugeRigidity where
  bijective g hg X i :=
    let e := GaugeRigidity.general g h hg X i
    g.actB_bijective_iff.mp ⟨e,LinearMap.injective_iff_surjective.mp e⟩

end OAI.NumberTheory.Transcendence
