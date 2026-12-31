module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Skiff.Trim.Rowlock

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Skiff.Trim
open scoped Ac
open _root_.CategoryTheory DG Filter Bench Thread

variable {I D : Type} {M : Machine I} [AddCommGroup D] {v : Skiff I D} {H : Hedge M}
  (x : v.Trim H) (o : H.Open) {C : Type} [SmallCategory C] {eff : D → Prop}
  (y : (H.grove.seeds eff).Rep C) (T : H.thread → C ⥤ C)


structure Gimbal where
  lift (X V) : x.beam y (X ⊗ₒ V) ≅ (T V).obj (x.beam y X)
  port (X Y) (f : Arr X Y) (V hf hg) :
    x.ply o y _ _ (right f V) hg ≫ (lift Y V).hom =
    (lift X V).hom ≫ (T V).map (x.ply o y X Y f hf)
  starboard (V W) (f : Mor V W) :
    ∃ τ : T V ⟶ T W, ∀ X hf,
      x.ply o y _ _ (left X (wire f)) hf ≫ (lift X W).hom =
      (lift X V).hom ≫ τ.app _
  fresh (X V) {Z} (t : x.beam y X ⟶ Z) :
    ∃ r : Region M, (∀ᶠ i in H.st.U.f, (M.bench i).S.Tiny (r i)) ∧
      ∀ (f : Arr V (tUnit _)) (g : Arr (tUnit _) V),
        Supported (fun i => H.region i \ r i) f →
        Supported (fun i => H.region i \ r i) g →
        (∀ᶠ i in H.st.U.f, f i ≫ₐ g i = aid _ ∧ g i ≫ₐ f i = aid _) →
        ∀ hf, ∃ u : (T V).obj Z ≅ Z,
          (lift X V).hom ≫ (T V).map t ≫ u.hom =
          x.ply o y _ _ (thenDo (left X f) (wire (tRUnit X).hom)) hf ≫ t

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Skiff.Trim
