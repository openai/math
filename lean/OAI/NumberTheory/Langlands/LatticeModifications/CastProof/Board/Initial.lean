module

public import OAI.NumberTheory.Langlands.LatticeModifications.CastProof.Board
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesPair

/-!
# Initial board
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.CastProof
open _root_.CategoryTheory AG Space Fix Comb _root_.OAI.NumberTheory.Langlands.Witt
variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {X Y : Space k}
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
  {a : X ⟶ torus p k n E} {D F : E → Fin n → ℤ} {u v : List (Step n E)} {s : Step n E}
  {f : Y ⟶ X}

namespace Board

open Langlands

private def pp (g : Y ⟶ chain p k u) (y : Y A) : Chain p u A :=
  (Chain.pt_bijective.surjective (g.app y)).choose

private lemma pp_pt (g : Y ⟶ chain p k u) (y : Y A) :
    (pp g y).pt = g.app y :=
  (Chain.pt_bijective.surjective (g.app y)).choose_spec

private lemma pp_map (g : Y ⟶ chain p k u) (φ : A ⟶ B) (y : Y A) :
    pp g (Y.map φ y) = (pp g y).baseChange φ.hom.toRingHom :=
  Chain.pt_bijective.injective (by rw [pp_pt, Chain.pt_baseChange, pp_pt, g.naturality])

lemma initial [Finite E] {h : Y ⟶ pair p k u v}
    (s : IsPullback h f (pair.fst .. ≫ chain.src ..) (a ≫ input p k n E)) :
    Nonempty (Board a 0 0 u v f) := by
  refine ⟨⟨fun y => pp (h ≫ pair.fst ..) y, fun y => pp (h ≫ pair.snd ..) y,
    pp_map _, pp_map _, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro A _ y
    apply Lats.pt_bijective.injective
    rw [seed_pt, ← Chain.pt_src, pp_pt]
    exact s.w_app y
  · intro A _ y
    apply Lats.pt_bijective.injective
    rw [seed_pt, ← Chain.pt_src, pp_pt]
    exact (congrArg (fun g => g.app (h.app y)) pair.condition_src.symm).trans (s.w_app y)
  · intro A _ y
    apply Lats.pt_bijective.injective
    rw [← Chain.pt_tgt, pp_pt, ← Chain.pt_tgt, pp_pt]
    exact congrArg (fun g => g.app (h.app y)) pair.condition_tgt
  · intro A _ y y' e c d
    replace c := congrArg Chain.pt c
    replace d := congrArg Chain.pt d
    simp only [pp_pt, comp_app] at c d
    exact s.app_ext ((pair.isPullback ..).app_ext c d) e
  · intro A _ x l r hl hr he
    obtain ⟨z, c, d⟩ := (pair.isPullback ..).exists_app l.pt r.pt
      (Prod.ext (congrArg Lats.pt (hl.trans hr.symm)) (congrArg Lats.pt he))
    obtain ⟨y, hy, e⟩ := s.exists_app z x (by
      rw [comp_app, c, chain.src_app, Chain.pt_src, hl, seed_pt])
    exact ⟨y, e, Chain.pt_bijective.injective (by rw [pp_pt, comp_app, hy, c]),
      Chain.pt_bijective.injective (by rw [pp_pt, comp_app, hy, d])⟩

end Board
end OAI.NumberTheory.Langlands.LatticeModifications.CastProof
