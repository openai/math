module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ruler

/-!
# Transport calibration across morphisms of tests
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Probe

theorem Test.Morphism.on_null {ι κ} {S : Test ι} {T : Test κ} (h : S.Morphism T)
    {X} (x : S.null X) :
    T.null ((cpx.map h.f).obj X) :=
  ((T.thick_null.comap (cpx.map h.f).exact).thick_le
    (fun Y y => T.null_of_rel (h.preserves Y y))) X x

private theorem pipe_aux {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) (obj : C → D) (map : ∀ {x y}, (x ⟶ y) → (obj x ⟶ obj y))
    (o : obj = F.obj) (m : HEq (@map) (@F.map)) :
    ∃ i j, CategoryTheory.Functor.mk obj map i j = F := by
  subst obj
  obtain rfl := eq_of_heq m
  exact ⟨F.map_id, F.map_comp,rfl⟩

namespace PIT.Ruler
variable {I : Type} {M : Machine I} {D ι : Type} [AddCommGroup D] {e : Edict M D ι}
  {σ : Type} [Finite σ] {s : Lab.Stencil σ ι} {d : σ → ℕ} {a : Ruler M D (Line ℚ d)}

/-- Obtain calibration from: go on the raw reel; rank & label on sheets;
additive Koszul-exactness by transport from a pencil. `o` and `m`
will be used with definally equal packet objects. -/
theorem of_pencil {κ} {S : Test κ} {s' : Lab.Stencil σ κ}
    (P : S.Pencil d s') (F : S.Morphism e.program.test)
    (k : a.Accepts e)
    (go : ∀ {t u} (g : t ⟶ u), e.program.Go false (a.sheet t) (a.sheet u) (a.reel.map g))
    (o : a.packet e k = (P.f ⋙ F.f).obj)
    (m : HEq (fun {t u} (g : t ⟶ u) => a.send e k g) (@(P.f ⋙ F.f).map))
    (r : ∀ x, e.program.test.rank (a.packet e k (bundle d x)) = 1)
    (l : ∀ x, e.program.test.label (a.packet e k (bundle d x)) = s.label x) :
    a.Calibrated e s := by
  obtain ⟨i,j,p⟩ := pipe_aux (P.f ⋙ F.f) _ (a.send e k) o m
  let h : a.Runs e := ⟨k,go,i,j⟩
  change a.pipe e h = _ at p
  refine ⟨h, ?_, r,l,?_⟩
  · rw [p]; infer_instance
  · intro x b _ w
    rw [p,← Functor.assoc,← Cube.map_tot]
    exact F.on_null (P.koszul x b w)

end PIT.Ruler
end OAI.NumberTheory.Langlands.LatticeModifications
