module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Triangle
import OAI.NumberTheory.Langlands.MeadowIso
import OAI.NumberTheory.Langlands.AG.MorphismsClosedPts
import OAI.NumberTheory.Langlands.AG.SpaceResidue
import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-!
# The triangular draw is isolated

Assume both lanes project their shade into the shade; and isolation
for the ordinary draw.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Triangle
open AG Space Shape _root_.CategoryTheory Axle

attribute [local instance_reducible] Roster.duo

private lemma field_rat {k : Type} [Field k] {X : Space k} [IsScheme X]
    {K : Type} [Field K] [Algebra k K] (x : X (.of k K)) (y : X (baseAlg k))
    (e : point x ⊥ = ratPt y) :
    x = X.map (fromBase _) y := by
  obtain ⟨A,t,h,hy⟩ := IsScheme.exists_chart (ratPt y)
  obtain ⟨φ,rfl⟩ := h.factor_rat y hy
  obtain ⟨ψ,rfl⟩ := h.factor x (by rintro _ ⟨q,rfl⟩; rwa [Subsingleton.elim q ⊥,e])
  rw [point_map,ratPt_map] at e
  have eq := h.point_isOpenEmbedding.injective e
  rw [← Space.map_comp]
  refine congrArg (fun f => X.map f t) (CommAlgCat.hom_ext (AlgHom.ext fun a => ?_))
  have mem : a - algebraMap k A (φ a) ∈ (primeMap ψ ⊥).asIdeal := by
    rw [eq]
    change φ.hom _ = 0
    rw [map_sub,AlgHom.commutes]; exact sub_self _
  change ψ.hom _ = 0 at mem
  rw [map_sub, AlgHom.commutes, sub_eq_zero] at mem
  exact mem

variable {R : Roster}

private lemma rat {X : Space R.k} (x : X R.home) :
    spot x = ratPt x := by
  rw [spot,bpt_comp]
  have : bpt (ptIso R.k).hom = ratPt (𝟙 (baseAlg R.k)) := by
    change ratPt ((ptIso _).hom.app ()) = _
    congr 1
  erw [this,ptMap_ratPt,ofPoint_id]

variable {S : Shape R}

def foot (S : Shape R) := spot (zero S)

lemma at_foot {K : Type} [Field K] [Algebra R.k K] (z : R.meadow S.Rung (.of R.k K)) :
    point z ⊥ = foot S ↔ z = (fun _ => 0) := by
  have := (R.meadow_affine S.Rung).scheme
  have e : (R.meadow S.Rung).map (fromBase (.of R.k K)) (zero S) = (fun _ => 0) :=
    funext fun _ => map_zero _
  rw [← e, foot, rat]
  exact ⟨field_rat _ _, fun h => by rw [h,point_map,ratPt, Subsingleton.elim (primeMap _ _) ⊥]⟩

lemma half_foot (c) :
    ptMap (half S c) (foot S.duo) = foot S := by
  rw [foot,foot,rat,rat,ptMap_ratPt]; rfl

lemma to_foot {p} (h : ∀ c, ptMap (half S c) p = foot S) : p = foot S.duo := by
  induction p using Pt.inductionField with
  | point K x =>
    apply (at_foot x).mpr
    apply ext_halves
    intro c
    exact (at_foot _).mp (h c)


variable {A : R.Alg}

local instance {l} : Group (S.atlas l A) := inferInstanceAs (Group (S.Matrices _))

lemma ext_lane {l} {x y : S.duo.atlas l A} (e : ∀ c, (lane S l c).app x = (lane S l c).app y) :
    x = y :=
  funext (fun (c,i) => congrFun (e c) i)

lemma rise_zero' (l) : (S.reedRise l).app (A := A) (fun _ => 0) = 1 := by
  change Matrices.map JetRing.of (rise 0) = _
  rw [rise_zero,map_one]; rfl

variable (b : Badge S R.home)

lemma draw_zero {d : Badge S.duo R.duo.home} (h : ∀ c, (lane S ⊤ c).app d.data = b.data) :
    (draw b).app (zero S.duo) = d.data := by
  apply ext_lane
  intro c
  rw [h]
  cases c
  · exact b.plumb_zero
  · change b.plumb.app (zero S) * (S.reedRise ⊤).app (fun _ => 0) = _
    rw [b.plumb_zero,rise_zero',mul_one]

def low (l : ℕ∞) := draw b ≫ S.duo.forget (le_top : l ≤ ⊤)

variable (l : ℕ∞) (z : R.meadow S.duo.Rung A)

lemma left :
    (lane S l false).app ((low b l).app z) =
      (riser (b.low l)).app ((half S false).app z) :=
  b.plumb_low ..

lemma right :
    (lane S l true).app ((low b l).app z) =
      (riser (b.low l)).app ((half S false).app z) *
        (S.reedRise l).app ((half S true).app z) := by
  rw [← b.plumb_low]
  let y := rise ((half S true).app z)
  change Matrices.map (JetRing.lower (le_top : l ≤ ⊤))
    ((show S.Matrices _ from b.plumb.app ((half S false).app z)) * Matrices.map JetRing.of y) = _
  rw [map_mul]
  exact congrArg₂ (· * ·) rfl (congrArg (fun f => Matrices.map f y)
    (show (JetRing.lower le_top).comp JetRing.of = _ from
      RingHom.ext (JetRing.lower_of le_top)))

lemma slide (c) (e : c = true → (half S false).app z = fun _ => 0) :
    (lane S l c).app ((low b l).app z) =
      (b.plumb ≫ S.forget le_top).app ((half S c).app z) := by
  rw [Space.comp_app,b.plumb_low]
  cases c
  · exact left ..
  · rw [right,e rfl]
    change (_ * ((S.reedRise _).app (fun _ => 0))) * _ = _
    rw [rise_zero',mul_one]; rfl

lemma isolated [PlumbAxleLaw S] {d : Badge S.duo R.duo.home}
    (h : ∀ l c p, p ∈ d.shade l → ptMap (lane S l c) p ∈ b.shade l) :
    Isolated d (draw b) := by
  obtain ⟨l,s,ho,m,n⟩ := PlumbAxleLaw.isolated b
  refine ⟨l,⋂ c, ptMap (half S c) ⁻¹' s, isOpen_iInter_of_finite fun _ =>
    ho.preimage (continuous_ptMap _), Set.mem_iInter.mpr fun c => ?_, ?_⟩
  · change ptMap _ (foot S.duo) ∈ s; rw [half_foot]; exact m
  intro p
  induction p using Pt.inductionField with
  | point K x =>
    intro h1 h2
    have key (c) (hz : c = true → ptMap (half S false) (point x ⊥) = foot S) :
        ptMap (half S c) (point x ⊥) = foot S := by
      apply n _ (Set.mem_iInter.mp h1 c)
      rw [ptMap_point,ptMap_point,← slide b l x c fun e => (at_foot _).mp (hz e)]
      exact h l c _ h2
    exact to_foot fun c => key c fun _ => key false (by simp)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Triangle
