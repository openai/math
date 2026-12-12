module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineReach
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Compactification
import OAI.NumberTheory.Transcendence.Geo.Betti.Turn

/-! # Smooth connected affine basics
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.SFT

variable {K : Type} [Field K] (s : (Sp K).pt ℂ) (A : SchFT K)

lemma connected_of_an [ConnectedSpace (A.pt s)] : ConnectedSpace A.X := by
  have e := (denseRange_geom A s).closure_range
  rw [connectedSpace_iff_univ, ← e]
  exact (isConnected_range
    (Scheme.pt.continuous_support.comp continuous_subtype_val)).closure

lemma rdim_constant [ConnectedSpace (A.pt s)] [Smooth A.π] (x y : A.X) :
    A.π.rdim x = A.π.rdim y :=
  have := connected_of_an s A
  A.π.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace x y

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.TopAffine

open SFT

local notation "z" => Sp.pt (algebraMap ℚ ℂ)

variable {A B : SchFT ℚ} {d e : ℤ}

lemma exists_good (A : SchFT ℚ) [Smooth A.π] [IsAffine A.X]
    [PathConnectedSpace (A.pt z)] : ∃ d, Good A d :=
  have := connected_of_an z A
  ⟨_, ‹_›, ‹_›, ‹_›, fun x => congrArg _ (rdim_constant z A x (Classical.ofNonempty))⟩

lemma Good.nonneg (ha : Good A d) : 0 ≤ d := by
  have := ha.connected
  have := connected_of_an z A
  rw [← ha.dim Classical.ofNonempty]
  positivity

lemma Good.prod (ha : Good A d) (hb : Good B e) : Good (A.prod B) (d+e) := by
  obtain ⟨_,_,_,hd⟩ := ha
  obtain ⟨_,_,_,he⟩ := hb
  exact ⟨inferInstance, prod_isAffine _ _,
    (prodPtHomeo A B z).symm.surjective.pathConnectedSpace (Homeomorph.continuous _),
    fun x => by rw [rdim_prod, Nat.cast_add, hd, he]⟩

lemma good_base : Good (base (Sp ℚ)) 0 := by
  have : Nonempty ((base (Sp ℚ)).pt z) := ⟨basePt z⟩
  exact ⟨inferInstanceAs (Smooth (𝟙 _)), inferInstanceAs (IsAffine (Sp ℚ)), inferInstance,
    fun x => by rw [rdim_base]; rfl⟩

lemma good_gm : Good (Gm ℚ) 1 :=
  ⟨inferInstance, inferInstance,
    (Gm.anHomeomorph z).symm.surjective.pathConnectedSpace (Homeomorph.continuous _),
    fun x => by rw [Gm.rdim_π]; rfl⟩

end OAI.NumberTheory.Transcendence.TopAffine
