module

public import OAI.NumberTheory.Langlands.LatticeModifications.WidenBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline

/-!
# Pencil witness at a single line
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bedplate

open _root_.CategoryTheory Probe DG Graph

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ} {L : Lab ι} {G : Graph} {r t : ℝ}

def CastLine (S : Bedplate L G) {M : Metal}
    (s : Lab.Stencil σ ι) (p : Line ℚ d)
    (R : Roll G (Line ℚ d) M.C.Obj)
    (Γ : S.C.Obj ⥤ M.C.Obj) (r : ℝ)
    (x : ∀ i, R.live i p → (Γ.obj (S.gen.obj i) ≅ R.obj i p)) : Prop :=
  ∃ f : Light S.C M d, Light.Shines f L s S.price r ∧
    ∃ y : Light.Frame f R S.gen, ∃ e : Light.trace f p ≅ Γ,
      ∀ i u, y.iso i p u = e.app _ ≪≫ x i u

namespace CastLine

variable {S : Bedplate L G} {M N : Metal} {s : Lab.Stencil σ ι}
    {p : Line ℚ d} {R R' : Roll G (Line ℚ d) M.C.Obj} {Γ : S.C.Obj ⥤ M.C.Obj}
    {x : ∀ i, R.live i p → (Γ.obj (S.gen.obj i) ≅ R.obj i p)}

lemma post [ComparisonAPI] (h : S.CastLine s p R Γ r x)
    (m : M.Good) {F : M.C ⟶ N.C} (k : F.Shows M.price N.price t) :
    S.CastLine s p (R.post F.h) (Γ ⋙ F.h) (r * t) (fun i u => F.h.mapIso (x i u)) := by
  obtain ⟨f,g,y,e,b⟩ := h
  refine ⟨_, g.post m k, y.fpost F,
    Light.tracePost f F p ≪≫ Functor.isoWhiskerRight e _, fun i u => ?_⟩
  erw [Light.Frame.fpost_iso, b, Functor.mapIso_trans]
  exact (Iso.trans_assoc
    ((Light.tracePost f F p).app (S.gen.obj i)) (F.h.mapIso (e.app _))
    (F.h.mapIso (x i u))).symm

lemma transfer (h : S.CastLine s p R Γ r x) (a : R.Match R') :
    S.CastLine s p R' Γ r (fun i u => x i (a.live u) ≪≫ a.iso i p u) := by
  obtain ⟨f,g,y,e,b⟩ := h
  refine ⟨_, g, y.usingMatch a, e, fun i u => ?_⟩
  rw [Light.Frame.usingMatch_iso, b, Iso.trans_assoc]

end CastLine

end OAI.NumberTheory.Langlands.LatticeModifications.Bedplate
