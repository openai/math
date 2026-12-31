module

public import OAI.NumberTheory.Langlands.AG.Factorial
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Atlas
import OAI.NumberTheory.Langlands.AG.PerfGCD.GCD
import OAI.NumberTheory.Langlands.MeadowOpen
import OAI.NumberTheory.Langlands.AG.Space.External
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Broad

/-! GCD affine total atlas. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

open _root_.CategoryTheory AG Space Shape

private lemma meadow (G : Ground) (ι : Type) : GCDAffine (G.meadow ι) := by
  obtain ⟨B,⟨b⟩⟩ := G.meadow_affine ι
  have : PerfectRing B G.p :=
    (isPerfect_spec G.p _).mp ((OpenImm.of_isIso b.hom).isPerfect G.p)
  refine ⟨B,fun _ => ?_,⟨b⟩⟩
  let A := AffSpace.Poly (baseAlg G.k) ι
  let g := ptIso G.k
  have : IsIso (AffSpace.map g.hom ι) :=
    (AffSpace.isPullback ..).isIso_fst_of_isIso
  let j : G.unitFlat ι ≅ Spec A :=
    asIso (AffSpace.map g.hom _) ≪≫ (asIso (AffSpace.ofSpec ..)).symm
  obtain ⟨f,e⟩ := Spec.map_surjective
    (b.hom ≫ G.meadowPerf ι ≫ perfection.proj G.p _ ≫ j.hom)
  have h : PerfectEquiv G.p (Spec.map f) := by
    rw [e]
    exact (PerfectEquiv.of_isIso _ _).comp ((PerfectEquiv.of_isIso _ _).comp
      ((PerfectEquiv.proj _ _).comp (PerfectEquiv.of_isIso _ _)))
  have : IsDomain A := inferInstanceAs (IsDomain (MvPolynomial ι G.k))
  have : IsGCDMonoid A := inferInstanceAs (IsGCDMonoid (MvPolynomial ι G.k))
  exact PerfGCD.of_perf h

private def split (G : Ground) (ι : Type) :
    G.meadow (Option ι) ≅ (G.line ×ₛ G.meadow ι) where
  hom := ⟨fun v => (v none,fun i => v (some i)),fun _ _ => rfl⟩
  inv :=
    { app := fun v i => Option.elim i v.1 v.2
      naturality := fun _ _ => funext (by rintro (_|i) <;> rfl) }
  hom_inv_id := Space.hom_ext (fun _ _ => funext (by rintro (_|i) <;> rfl))
  inv_hom_id := rfl

private def solo (G : Ground) : G.meadow Unit ≅ G.line where
  hom := ⟨fun v => v (),fun _ _ => rfl⟩
  inv := ⟨fun v _ => v,fun _ _ => rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

variable {R : Roster}

public lemma total_gcd (S : Shape R) (l : ℕ) :
    GCDAffine (R.line ×ₛ S.atlas l) := by
  rcases eq_or_ne l 0 with rfl|h
  · rw [Nat.cast_zero]
    have := S.atlas_zero_iso
    have := (prod.isPullback R.line (S.atlas 0)).isIso_fst_of_isIso
    obtain ⟨B,g,⟨b⟩⟩ := meadow R.toGround Unit
    exact ⟨B,g,⟨b ≪≫ solo R.toGround ≪≫ (asIso (prod.fst (Y := S.atlas 0))).symm⟩⟩
  have : NeZero l := ⟨h⟩
  obtain ⟨B,g,⟨b⟩⟩ := meadow R.toGround (Option (S.Full l))
  have c : GCDAffine (R.line ×ₛ R.meadow (S.Full l)) :=
    ⟨B,g,⟨b ≪≫ split _ _⟩⟩
  have e := reed_open (S := S) (l := l)
  exact c.openImm (e.2.base (prod.map_snd_pb _ _))
    (.of_pullback (prod.isPullback _ _)
      ((R.meadow_affine Unit).of_iso (solo _)) e.1 .pt)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed
