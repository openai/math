module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.CodeExt
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageDimension

/-!
# Rigidity of code sections

For affine coefficients over an AV, a section is determined by
its value at one point. Hence every section on the defect gives
a commutative associative law.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {k : Type} [Field k] {A G : AGp (Sp k)} {X Y : SFT (Sp k)}
variable {R R' : Type} [CommRing R] [CommRing R']
    {s : (Sp k).pt R} {s' : (Sp k).pt R'}

lemma affine_rigid [IsProper X.π] [IsIntegral X.X] [IsAffine Y.X]
    [Nontrivial R] (x : X.pt s) {f g : X ⟶ Y} (e : f.pt x = g.pt x) : f = g := by
  let u := x.val.hom.appTop ≫ (Scheme.ΓSpecIso _).hom
  have e' : x.val.hom ≫ f.hom = x.val.hom ≫ g.hom :=
    congrArg Scheme.pt.hom (congrArg Subtype.val e)
  have : Mono u := by
    let := (isField_of_universallyClosed k X.π).toField
    exact (ConcreteCategory.mono_of_injective u u.hom.injective)
  refine SFT.Hom.ext (ext_of_isAffine ((cancel_mono u).mp ?_))
  unfold u
  rw [← Scheme.Hom.comp_appTop_assoc, e', Scheme.Hom.comp_appTop_assoc]

lemma Good.integral_domain (hA : A.Good) : IsIntegral A.alg.X := by
  have := hA.geomIntegral
  exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian A.alg.π

lemma Good.prod_integral (hA : A.Good) (Y : SFT (Sp k)) [IsIntegral Y.X] :
    IsIntegral (A.alg.prod Y).X := by
  have := hA.geomIntegral
  exact inferInstanceAs (IsIntegral (Limits.pullback A.alg.π Y.π))

lemma proper_prod (X Y : SFT (Sp k)) [IsProper X.π] [IsProper Y.π] :
    IsProper (X.prod Y).π :=
  inferInstanceAs (IsProper (Limits.pullback.fst X.π Y.π ≫ X.π))

variable [IsLocalRing R] [IsLocalRing R']

lemma Cochain.rigid [IsProper X.π] [IsIntegral X.X] [IsAffine G.alg.X] (x : X.pt s)
    {a b : G.Cochain X} (e : a.d = b.d) (hx : a.val x = b.val x) :
    a = b := by
  obtain ⟨f,hf⟩ := exists_ofHom (r := a - b) (by simp [e])
  have const : f = X.toBase ≫ G.zeroHom := by
    apply affine_rigid x
    rw [← raw_run, ← ofHom_val, hf, sub_val, hx, sub_self, SFT.pt_comp, zeroHom_pt]
  rw [← sub_eq_zero, ← hf, const]
  ext1; simp

namespace Code

variable {c : G.Code A.alg} {b : G.Cochain (A.alg.prod A.alg)}

private lemma binary_map (hb : b.d = c.defect) (φ : R →+* R') (h : s.map φ = s')
    (x y : A.pt s) :
    b.binary (A.map φ h x) (A.map φ h y) =
      c.val φ h (A.rawEquiv _ (x+y)) -
      c.val φ h (A.rawEquiv _ x) - c.val φ h (A.rawEquiv _ y) +
      G.map φ h (b.binary x y) := by
  rw [Cochain.binary, ← transfer_duo, b.move, hb]
  simp [defect,Cochain.binary,duo]

variable [IsAffine G.alg.X]

private lemma comm_aux (hb : b.d = c.defect) [IsProper X.π] [IsIntegral X.X]
    (f g : X ⟶ A.alg) (o u : X.pt s) (ho : A.run f o = A.run g o) :
    b.binary (A.run f u) (A.run g u) = b.binary (A.run g u) (A.run f u) := by
  let l : G.Cochain X := ⟨fun u => b.binary (A.run f u) (A.run g u)⟩
  let r : G.Cochain X := ⟨fun u => b.binary (A.run g u) (A.run f u)⟩
  have e : l.d = r.d := by
    ext1
    simp [l,r,Cochain.d_val,run_transferPt,binary_map hb,add_comm]
    abel
  exact congrArg (Cochain.ev u) (Cochain.rigid o e (by simp [l,r,ho]))

private lemma assoc_aux (hb : b.d = c.defect) [IsProper X.π] [IsIntegral X.X]
    (f g h : X ⟶ A.alg) (o u : X.pt s)
    (hf : A.run f o = 0) (hg : A.run g o = 0) (hh : A.run h o = 0) :
    let x := A.run f u; let y := A.run g u; let z := A.run h u
    b.binary x y + b.binary (x+y) z = b.binary y z + b.binary x (y+z) := by
  let l : G.Cochain X := ⟨fun u => b.binary (A.run f u) (A.run g u) +
    b.binary (A.run f u + A.run g u) (A.run h u)⟩
  let r : G.Cochain X := ⟨fun u => b.binary (A.run g u) (A.run h u) +
    b.binary (A.run f u) (A.run g u + A.run h u)⟩
  have e : l.d = r.d := by
    ext1
    simp only [l,r,Cochain.d_val,run_transferPt]
    rw [← map_add (A.map ..), ← map_add (A.map ..)]
    simp only [binary_map hb]
    simp only [map_add,add_assoc]
    abel
  exact congrArg (Cochain.ev u) (Cochain.rigid o e (by simp [l,r,hf,hg,hh]))

lemma law (hA : A.AbVar) (hb : b.d = c.defect) : c.IsLaw b := by
  have := hA.proper
  have := hA.toGood.integral_domain
  have := proper_prod A.alg A.alg
  have := hA.toGood.prod_integral A.alg
  refine ⟨hb, ?_, ?_⟩
  · intro R _ _ s x y
    simpa [run,duo] using comm_aux hb (SFT.fst _ _) (SFT.snd _ _)
      (A.duo 0 0) (A.duo x y) (by simp [run,duo])
  · intro R _ _ s x y z
    have := proper_prod A.alg (A.alg.prod A.alg)
    have := hA.toGood.prod_integral (A.alg.prod A.alg)
    simpa [run,duo] using assoc_aux hb (SFT.fst _ _)
      (SFT.snd _ _ ≫ SFT.fst _ _) (SFT.snd _ _ ≫ SFT.snd _ _)
      (SFT.pairPt (A.rawEquiv _ 0) (A.duo 0 0)) (SFT.pairPt (A.rawEquiv _ x) (A.duo y z))
      (by simp [run]) (by simp [run,duo]) (by simp [run,duo])

end Code

end OAI.NumberTheory.Transcendence.AGp
