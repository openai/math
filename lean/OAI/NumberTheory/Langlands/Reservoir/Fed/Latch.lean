module
public import OAI.NumberTheory.Langlands.Reservoir.Aqueduct
public import OAI.NumberTheory.Langlands.Price.CompareDefs
import OAI.NumberTheory.Langlands.Reservoir.Pike

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac

open DG _root_.CategoryTheory
variable {I : Type} {U : UFrame I} {P : I → Cloud} {w : Width}
  [Serre.Available.{0}] [Brew] [∀ i, QLinear (P i).C] [Db.Law]
  {E : DGCat.{0}} [Stable E]

namespace Fed
variable {m : Feed U P w E} {Q : Price E.triCat} {p : ℝ} {z : ℂ} (s : Fed m Q p z)

/-- Pin to L under any coarse bound at the constructing price. -/
lemma latch {G : Eff U P w ⟶ E} {g : (Eff U P w).Obj ⥤ E.Obj}
    (j : G.h ≅ g) (u : ∀ X, m.top X ≅ g.obj (full U P w X))
    (n : ∀ X Y f, m.valve X Y f ≫ (u Y).hom =
      (u X).hom ≫ g.map (fullMap U P w X Y f))
    (h : ∃ l r : ℝ, ∀ M, Q.Ioc l r (g.obj ((Db.up _).obj M))) :
    s.L = G ∧ ∃ e : s.L.h ≅ g, ∀ X,
      (s.streamIso X).hom ≫ e.hom.app _ = (u X).hom := by
  obtain ⟨r, e, z⟩ := pike (Iso.refl _) j s.sent h (fun X => (s.streamIso X).symm ≪≫ u X)
    (by
      intro X Y f
      apply (cancel_epi (s.streamIso X).hom).mp
      rw [← Category.assoc, ← s.stream_nat]
      simp [n])
  exact ⟨r, e, fun X => by simp [z]⟩

/-- L is independent of the constructing price along any Disp edge. -/
lemma synchronized {Q' : Price E.triCat} {p' z'} (t : Fed m Q' p' z') {d : ℝ}
    (h : Q'.Disp Q d) :
    s.L = t.L ∧ ∃ e : s.L.h ≅ t.L.h, ∀ X,
      (s.streamIso X).hom ≫ e.hom.app _ = (t.streamIso X).hom :=
  s.latch (Iso.refl _) _ t.stream_nat
    ⟨_, _, fun M => ⟨h.high (t.sent M).1, h.low (t.sent M).2⟩⟩

end Fed
end OAI.NumberTheory.Langlands.Reservoir
