module

public import OAI.NumberTheory.Transcendence.Geo.Log.StrictSmooth
public import OAI.NumberTheory.Transcendence.Geo.Affine.LowDifferential

/-! # Relative differential pullback vanishes along thin maps
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Low

lemma relation_mapOs {X Y : Scheme.{u}} {f : X ⟶ Y} [IsReduced X] {n : ℤ}
    (h : Y.Low (Set.range f) n) {m : ℕ} (hm : n < m)
    (x : X) (a : Fin m → Γ(Y, ⊤)) :
    ∃ p : MvPolynomial (Fin m) ℤ, p ≠ 0 ∧
      MvPolynomial.aeval (fun i => f.mapOs x (Y.germOs ⊤ _ trivial (a i))) p = 0 := by
  obtain ⟨p,hp,e⟩ := h.relation f (Set.mem_range_self) hm a
  refine ⟨p,hp,?_⟩
  have e' (i : Fin m) : f.mapOs x (Y.germOs ⊤ (f x) trivial (a i)) =
      X.germOs ⊤ x trivial (f.appTop (a i)) :=
    (f.mapOs_germOs ⊤ x (show f x ∈ (⊤ : Y.Opens) from trivial) (a i)).trans rfl
  simp_rw [e']
  let g := (X.germOs ⊤ x trivial).toIntAlgHom
  refine (MvPolynomial.comp_aeval_apply (f.appTop ∘ a) g p).symm.trans ?_
  rw [e, map_zero]

end AlgebraicGeometry.Scheme.Low

namespace OAI.NumberTheory.Transcendence.LogFam.Map

variable {S T : LogSch} {A : LogFam S} {B : LogFam T} {f : S ⟶ T} {n : ℤ}

lemma pieceMap_eq_zero (g : A.Map B f) (x : A.X)
    [IsAffine B.X] [IsReduced A.X]
    {k : Type*} [Field k] [CharZero k] (char : k →+* A.X.Os x)
    (s : A.π.IsStrict) (t : B.π.IsStrict) (h : A.π.hom.SmoothAt x)
    (low : B.X.Low (Set.range g.hom.hom) n)
    {m : ℤ} (hm : n < m) :
    (g.allows x).pieceMap m = 0 := by
  obtain neg|pos := lt_or_ge m 0
  · have := (A.diff.stalk x).piece_subsingleton_neg neg
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  lift m to ℕ using pos
  let y := g.hom.hom x
  apply LinearMap.ext_on ((B.diff.stalk y).wedge_span
    (B.span_dx_of_strict (t y) (isAffineOpen_top _) trivial))
  rintro _ ⟨v,hv,rfl⟩
  rw [LinearMap.zero_apply, Diff.Allows.pieceMap_wedge]
  choose a ha using fun i => hv (Set.mem_range_self i)
  have e : (g.allows x).omegaMap ∘ v =
      (A.diff.stalk x).dx ∘
        (fun i => g.hom.hom.mapOs x (B.X.germOs ⊤ _ trivial (a i))) := by
    funext i
    rw [Function.comp_apply, ← ha i, Function.comp_apply,
      Diff.Allows.omegaMap_dx]
    rfl
  rw [e]
  obtain ⟨p,hp,hzero⟩ := low.relation_mapOs hm x a
  obtain ⟨b⟩ := A.exists_strict_basis (s x) h
  have := (A.diff.stalk x).piece_free b m
  have : _root_.IsReduced (A.total.X.𝒪.stalk x) :=
    inferInstanceAs (_root_.IsReduced (A.X.presheaf.stalk x))
  refine Affine.alternating_deriv_eq_zero ?_ _ (A.diff.stalk x).dx_mul _ _ hp hzero
  intro z a e ha
  by_contra hz
  have hu := (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero (α := k) |>.mpr hz)).map char
  rw [map_intCast] at hu
  exact ha (hu.mul_right_eq_zero.mp e)

end OAI.NumberTheory.Transcendence.LogFam.Map
