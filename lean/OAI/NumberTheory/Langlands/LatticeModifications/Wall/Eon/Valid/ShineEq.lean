module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Shine
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Untint
import OAI.NumberTheory.Langlands.AG.Space.AlgPoint

/-!
# Testing shine on geometric badges.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

namespace Eon.Valid

variable {R : Roster} [ReelBase R] {S : Shape R} {D : Setting R}
  {a : ℕ} {q : Eon} {h : q.Valid S a}
  {i : R.I} {α : Type}

omit [ReelBase R] in
private lemma picked_extension {A B : R.Alg}
    [PerfectRing A R.p] [PerfectRing B R.p]
    (hA : IsField A) (hB : IsField B)
    (p : Scan D (h.reed i α)) (φ : A ⟶ B)
    {b : Badge S A} {z} (hz : h.Named i b z)
    (d c) :
    palette.Picked (p.pick (b.map φ).inspector d) ((h.piece i).map φ z) c ↔
      palette.Picked (p.pick b.inspector d) z c := by
  rw [← b.map_inspector, ← p.map]
  exact Lamp.picked_map_iff (z := z) hA hB ((p.base b.inspector d).trans hz.low) φ c

lemma eq_light [Subsingleton R.I] [S.SirenLaw] [Finite α]
    {x : D.Dye α} (hx : h.Clear x)
    (p : Scan D (h.reed i α))
    (hp : ∀ ⦃K : Type⦄ [Field K] [Algebra R.k K] [ZeroCast K R.p] [PerfectRing K R.p]
        [IsAlgClosed K] (b : Badge S (CommAlgCat.of R.k K)) d z c,
      palette.Picked (p.pick b.inspector d) z c ↔
        palette.Picked ((h.light i x).pick b.inspector d) z c) :
    p = h.light i x := by
  refine (shines_one hx).unique ?_ (shines_light hx)
  intro A _ hA b z hz d c t
  obtain ⟨K,_,_,_,_,_,φ,_⟩ := pointAlgPerfect R.p (X := Spec A) (point (𝟙 A) t)
  have hK : IsField (CommAlgCat.of R.k K) := Field.toIsField K
  exact (picked_extension hA hK p φ hz d c).symm.trans ((hp (b.map φ) d _ c).trans
    ((picked_extension hA hK _ φ hz d c).trans (shines_light hx hA _ _ hz d c t)))

end Eon.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
