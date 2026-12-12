module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellPBC
public import OAI.NumberTheory.Transcendence.MumfordTate.M.StageCell

/-!
# Étale proper base change on measuring stages

Convenience wrappers `strict_et` for the strictly local case, and
`spread_et` for extending a fiber class.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Stage

variable (S : Stage) {A : Type} [CommRing A] [Algebra ℚ A]

private lemma pbProper (x : A) (i) : IsProper ((S.atPt x).X i).π := by
  have := S.projective_atPt x i
  exact IsProjective.isProper _

variable [EtCellPBC.{0}]

section

variable [StrictHenselian A] {B : Type} [CommRing B] [Algebra ℚ B] [StrictHenselian B]
  {x : A} {z : B} (f : A →+* B) [IsLocalHom f] (e : f x = z)

theorem strict_et (n : ℕ) [NeZero n] (i : ℤ) :
    Function.Bijective ((S.change f e).pullHet (ZMod n) i) :=
  EtCellPBC.local_ZMod (S.isCart_change f e) (pbProper S x) n i

theorem strict_ETZ (p : ℕ) [Fact p.Prime] (i : ℤ) :
    Function.Bijective ((S.change f e).pullETZ p i) :=
  EtCellPBC.local_ETZ (S.isCart_change f e) (pbProper S x) p i

theorem strict_ET (p : ℕ) [Fact p.Prime] (i : ℤ) :
    Function.Bijective ((S.change f e).pullET p i) :=
  EtCellPBC.local_ET (S.isCart_change f e) (pbProper S x) p i

end

theorem spread_et {K : Type} [Field K] [Algebra ℚ K] [IsAlgClosed K]
    (x : A) (z : K) (f : A →+* K) (he : f x = z) (n : ℕ) [NeZero n] (i : ℤ)
    (y : (S.atPt z).Het (ZMod n) i) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℚ B)
      (j : A →+* B) (g : B →+* K) (e : g (j x) = z),
      j.Etale ∧ g.comp j = f ∧ ∃ b, (S.change g e).pullHet (ZMod n) i b = y := by
  obtain ⟨B, _, j, hj, g, c, a, ha⟩ :=
    EtCellPBC.spread (S.isCart_change f he) (pbProper S x)
      (R := ZMod n) isOfFinAddOrder_of_finite y
  obtain ⟨j, rfl⟩ : ∃ j', Sp.map j' = j := ⟨_, Sp.map_pre j⟩
  obtain ⟨g, rfl⟩ : ∃ g', Sp.map g' = g := ⟨_, Sp.map_pre g⟩
  let := (j.comp (algebraMap ℚ A)).toAlgebra
  have hc : g.comp j = f := spMap_inj ((Sp.map_comp ..).trans c)
  subst f
  refine ⟨B, _, _, j, g, he,
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp hj, rfl,
    EtCellPBC.on_chart c (S.change j rfl) ?_ a ha⟩
  rw [← S.change_change j rfl g he]
  simp

end OAI.NumberTheory.Transcendence.MumfordTate.M.Stage
