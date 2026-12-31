module

public import OAI.NumberTheory.Langlands.FRepMatrix
public import OAI.NumberTheory.Langlands.WD.Map
public import OAI.NumberTheory.Langlands.WD.Morphism

/-!
# WD matrices
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM


open Module WeilDegree

variable {n k l W : Type} [Field k] [Field l] [CharZero k] [CharZero l]
  [Fintype n] [DecidableEq n]
  [Group W] [TopologicalSpace W] [WeilDegree W]

def mon (D : WD k W) (b : Basis n k D) := LinearMap.toMatrix b b D.N

/-- `D` in basis `b` displays the model over k of `D'` in basis `b'`. -/
structure Displays (f : k →+* l) (D : WD k W) (b : Basis n k D)
    (D' : WD l W) (b' : Basis n l D') : Prop where
  weil (w : W) : (D.r.toMatrix b w).map f = D'.r.toMatrix b' w
  mono : (mon D b).map f = mon D' b'

variable {D : WD k W} {b : Basis n k D} {D' : WD l W} {b' : Basis n l D'} {f : k →+* l}

theorem displays_map (D : WD k W) (b : Basis n k D) (f : k →+* l) :
    ∃ b', Displays f D b (D.map f) b' := by
  let := f.toAlgebra
  exact ⟨Algebra.TensorProduct.basis l b,
    fun w => (LinearMap.toMatrix_baseChange l (D.r.ρ w) b b).symm,
    (LinearMap.toMatrix_baseChange l D.N b b).symm⟩

omit [CharZero k] in
theorem transport_matrix {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module k U] [Module k V] (b : Basis n k U) (e : U ≃ₗ[k] V)
    {s : End k U} {t : End k V} (h : ∀ x, e (s x) = t (e x)) :
    LinearMap.toMatrix (b.map e) (b.map e) t = LinearMap.toMatrix b b s := by
  ext i j
  simp [LinearMap.toMatrix_apply,← h]

namespace Displays

theorem of_equiv (h : Displays f D b D' b') {D'' : WD l W} (e : D'.Equiv D'') :
    Displays f D b D'' (b'.map e.toLinearEquiv) :=
  ⟨fun w => (h.weil w).trans (transport_matrix b' e.toLinearEquiv (e.intertwine w)).symm,
    h.mono.trans (transport_matrix b' e.toLinearEquiv e.map_N).symm⟩

theorem unique (h : Displays f D b D' b') {D'' : WD l W} {b'' : Basis n l D''}
    (h' : Displays f D b D'' b'') : D'.Iso D'' := by
  refine ⟨⟨FRep.equivOfToMatrixEq b' b'' (fun w => (h.weil w).symm.trans (h'.weil w)), ?_⟩⟩
  let u := (b'.equiv b'' (.refl _)).toLinearMap
  suffices u ∘ₗ D'.N = D''.N ∘ₗ u from LinearMap.congr_fun this
  apply (LinearMap.toMatrix b' b'').injective
  unfold u
  rw [LinearMap.toMatrix_comp _ b', LinearMap.toMatrix_comp _ b'',
    LinearMap.toMatrix_basis_equiv, one_mul, mul_one]
  exact h.mono.symm.trans h'.mono

theorem iso (h : Displays f D b D' b') : (D.map f).Iso D' := by
  obtain ⟨_,g⟩ := displays_map D b f
  exact g.unique h

theorem of_iso (b : Basis n k D) (h : (D.map f).Iso D') :
    ∃ b', Displays f D b D' b' := by
  obtain ⟨_,g⟩ := displays_map D b f
  obtain ⟨e⟩ := h
  exact ⟨_,g.of_equiv e⟩

theorem char (h : Displays f D b D' b') (w : W) :
    f (D.r.char w) = D'.r.char w := by
  rw [D.r.char_eq_trace_toMatrix b, D'.r.char_eq_trace_toMatrix b', ← h.weil]
  simp [Matrix.trace]

end Displays

theorem display_char (h : (D.map f).Iso D') (w : W) :
    f (D.r.char w) = D'.r.char w := by
  obtain ⟨_,h⟩ := Displays.of_iso (finBasis _ _) h
  exact h.char w

theorem display (f : k →+* l) (D' : WD l W) (b' : Basis n l D')
    (hw : ∀ w i j, D'.r.toMatrix b' w i j ∈ Set.range f)
    (hn : ∀ i j, mon D' b' i j ∈ Set.range f) :
    ∃ D b, Displays f D b D' b' := by
  obtain ⟨φ,hφ⟩ := Matrix.exists_hom_lift _ f f.injective hw
  choose m hm using hn
  let X := FRep.ofMatrix φ
  let b := FRep.ofMatrixBasis φ
  let N : End k X := Matrix.toLin b b (Matrix.of m)
  let u := f.mapMatrix.comp (LinearMap.toMatrixAlgEquiv b).toAlgHom.toRingHom
  let v := LinearMap.toMatrixAlgEquiv b'
  have iu : Function.Injective u :=
    (Matrix.map_injective f.injective).comp (LinearMap.toMatrixAlgEquiv b).injective
  have hr (w : W) : u (X.ρ w) = v (D'.r.ρ w) := by
    change f.mapMatrix ((FRep.ofMatrix φ).toMatrix (FRep.ofMatrixBasis φ) w) = _
    rw [FRep.toMatrix_ofMatrixBasis]
    exact DFunLike.congr_fun hφ w
  have hN : u N = v D'.N := by
    change ((LinearMap.toMatrix b b) ((Matrix.toLin b b) (Matrix.of m))).map f = _
    rw [LinearMap.toMatrix_toLin]
    exact Matrix.ext hm
  have smul (a : k) (x : End k X) : u (a • x) = f a • u x := by
    ext i j
    change f ((LinearMap.toMatrix b b) (a • x) i j) = _
    rw [map_smul,Matrix.smul_apply,smul_eq_mul,map_mul]
    rfl
  have nil : IsNilpotent N := by
    obtain ⟨t,h⟩ := D'.nilpotent
    exact ⟨t,iu (by rw [map_pow,hN,← map_pow,h,map_zero,map_zero])⟩
  have ho : X.OpenKer := by
    refine FRep.openKer_iff_eventually.mpr (D'.openKer.eventually.mono fun w h => iu ?_)
    rw [hr,h,map_one,map_one]
  have rel (w : W) : X.ρ w * N = (q W : k) ^ deg w • (N * X.ρ w) := by
    apply iu
    rw [map_mul,smul,map_zpow₀,map_natCast,map_mul,hr,hN,
      ← map_mul,← map_mul,← map_smul]
    exact congrArg v (LinearMap.ext (D'.relation w))
  exact ⟨⟨X,N,nil,fun w => LinearMap.congr_fun (rel w),ho⟩,b,hr,hN⟩

end OAI.NumberTheory.Langlands.GM
