module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Meridian.Galois
public import OAI.NumberTheory.Langlands.GeomAPI
public import OAI.NumberTheory.Langlands.FRep.FRepInductionBasic

/-!
# Meridian digit book by induction

Induce the sum of all Galois characters. Keep coset coordinates so the
book entries are over the integral ring itself.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Meridian

open RepresentationTheory.Langlands

open _root_.NumberField

section induced

variable {G H : Type} [Group G] [Group H] {f : H →* G} [f.range.FiniteIndex]
  (s : CosetSection f) [Fintype (G ⧸ f.range)] [DecidableEq (G ⧸ f.range)]
  {k : Type} [Field k] {I : Type} [Fintype I] [DecidableEq I]

lemma coord_basis (hf : Function.Injective f) (c : I → H →* k) :
    let X := FRep.pi (fun i => FRep.line (c i))
    ∃ b : Module.Basis ((G ⧸ f.range) × I) k (X.ind f),
      ∀ g x i j, (X.ind f).toMatrix b g (g • x, i) j =
        if (x,i) = j then c i (s.cocycle g x) else 0 := by
  intro X
  let e := (X.indCoordsEquiv hf s).trans (show _ ≃ₗ[k] ((G ⧸ f.range) × I → k) from
    { toFun := fun y j => y j.1 j.2
      invFun := fun z x i => z (x, i)
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl })
  let b := Module.Basis.ofEquivFun e
  have rep (y) (x : G ⧸ f.range) (i : I) :
      b.repr y (x, i) = (X.indCoords f s y x i : k) := by
    change b.equivFun y _ = _
    rw [show b.equivFun = e from Module.Basis.equivFun_ofEquivFun _]; rfl
  refine ⟨b, fun g x i j => ?_⟩
  rw [FRep.toMatrix_apply,LinearMap.toMatrix_apply, rep, X.indCoords_ρ]
  change c i _ * (X.indCoords f s (b j) x i : k) = _
  rw [← rep,b.repr_self,Finsupp.single_apply]
  simp only [eq_comm (a:=j)]
  split <;> simp


lemma matrix_ind (hf : Function.Injective f)
    {R : Type} [CommRing R] (c : I → H →* R) (j : R →+* k) (hj : Function.Injective j) :
    let A := (G ⧸ f.range) × I
    let X := FRep.pi (fun i => FRep.line (j.toMonoidHom.comp (c i)))
    ∃ M : G →* Matrix A A R,
      (X.ind f).Iso (.ofMatrix (j.mapMatrix.toMonoidHom.comp M)) ∧
      (∀ i, ∃ a : A, ∀ h, M (f h) a a = c i h) ∧
      ∀ g, (∀ y, ∃ h, f h = y * g * y⁻¹ ∧ ∀ i, c i h = 1) → M g = 1 := by
  dsimp only
  let X := FRep.pi (fun i => FRep.line (j.toMonoidHom.comp (c i)))
  obtain ⟨s,hs⟩ := CosetSection.exists_apply_eq (f := f) 1
  obtain ⟨b,hb⟩ := coord_basis s hf (fun i => j.toMonoidHom.comp (c i))
  obtain ⟨M,hM⟩ := Matrix.exists_hom_lift ((X.ind f).toMatrix b) j hj (by
    rintro g ⟨x,i⟩ a
    rw [← smul_inv_smul g x,hb]
    split
    · exact ⟨_,rfl⟩
    · exact ⟨0,map_zero j⟩)
  have rows (g x h) (eqn : s x * f h = g * s x) (i a) :
      M g (x,i) a = if (x,i) = a then c i h else 0 := by
    have e : g • x = x := by
      rw [← s.mk_mul_apply,← eqn,coset_mul_apply,s.mk_apply]
    have eqh : s.cocycle g x = h := s.tail_eq hf eqn
    have eb := hb g x i a
    rw [e,eqh] at eb
    apply hj
    change (j.mapMatrix.toMonoidHom.comp M) g _ _ = _
    rw [hM,eb]
    split
    · rfl
    · rw [map_zero]
  refine ⟨M,?_,?_,?_⟩
  · rw [hM]
    exact FRep.iso_ofMatrix _ _
  · intro i
    refine ⟨(↑(1 : G),i), fun h => ?_⟩
    rw [rows _ _ h (by simp [hs]),ite_eq_left rfl]
  · intro g hg
    refine Matrix.ext ?_
    rintro ⟨x,i⟩ a
    obtain ⟨h,hh,hc⟩ := hg (s x)⁻¹
    rw [rows g x h (by simp [hh,mul_assoc]),hc,Matrix.one_apply]

end induced


variable [PeriodRings]

class Ops : Prop where
  pi {F : Type} [Field F] [NumberField F] {I : Type} [Finite I]
    {A : I → FRep (QpBar 5) (AbsGal F)} :
    (∀ i, (A i).Geometric) → (∀ i, (A i).Effective) →
      (FRep.pi A).Geometric ∧ (FRep.pi A).Effective
  iso {A B : FRep (QpBar 5) (AbsGal ℚ)} :
    A.Iso B → A.Geometric → A.Effective → B.Geometric ∧ B.Effective

variable {F : Type} [Field F] [NumberField F]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] [FullLocal K]
  {e : ClosureHom ℚ F} {P : Pin F} {D : District F}
  {w : InfinitePlace ℚ} {X : Prolong K (.id ℚ) w}
  (s : Dial e P X) (B : ∀ d : ℕ, ∀ m : ℤ, Badge D P s.v s.δ (d + m).toNat (d - m).toNat)

theorem book [Ops] [IndGeomAPI] (n : ℕ) : Nonempty ((make s B).Book n) := by
  classical
  let f := e.galMap.toMonoidHom
  have hf : Function.Injective f := e.injective_galMap e.finite
  let := Fintype.ofFinite (AbsGal ℚ ⧸ f.range)
  let I := Σ d : Set.Iic n, Set.Icc (- (d.val : ℤ)) (d.val : ℤ)
  let c (i : I) := (B i.1 i.2).β
  obtain ⟨M,hM,diag,ker⟩ := matrix_ind hf
    (fun i => (Units.coeHom _).comp (c i).toMonoidHom) inc emb_inc.injective
  obtain ⟨g,l⟩ := Ops.pi (A := fun i => FRep.line (exChar (c i)))
    (fun i => (B _ _).geometric) (fun i => (B _ _).effective)
  obtain ⟨mg,ml⟩ := Ops.iso hM (g.galInd e) ((g.effective_galInd_iff e).mpr l)
  have ef (x) : f (fieldMask.toAbs e x) = x.val := fieldMask.galMap_toAbs e x
  refine ⟨⟨_, M, mg, ml, ?_, ?_⟩⟩
  · intro d hd m hm
    obtain ⟨a,ha⟩ := diag ⟨⟨d,hd⟩, ⟨m,abs_le.mp hm⟩⟩
    refine ⟨a, fun x => ?_⟩
    rw [← ef x,ha]
    rfl
  · intro g hg ht
    apply ker
    intro y
    let x : fieldMask e := ⟨_, hg y⟩
    refine ⟨fieldMask.toAbs e x, ef x, fun i => ?_⟩
    exact congrArg Units.val (ht _ i.1.property _ (abs_le.mpr i.2.property) y)

open GlobalLanglandsGroup

theorem hasMeridian [FullLocalBasic K] [FullLocalMoveArch K] [HasPicard K] [Picard K]
    [FullLocalPicard K] [HasAvatar] [PNT.FrobeniusDensity] [LocalReciprocity]
    [Ops] [IndGeomAPI]
    (pin : ∀ (F : Type) [Field F] [NumberField F], District F → Nonempty (Pin F)) :
    HasMeridian K := by
  constructor
  intro w X
  obtain ⟨F,_,_,⟨D⟩⟩ := district_exists
  obtain ⟨P⟩ := pin F D
  obtain ⟨s⟩ := Dial.build D (.of (algebraMap ℚ F)) P X
  let B (d : ℕ) (m : ℤ) := (badge D P s.v s.δ (d + m).toNat (d - m).toNat).some
  exact ⟨make s B, valid s B (book s B), oriented s B⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Meridian
