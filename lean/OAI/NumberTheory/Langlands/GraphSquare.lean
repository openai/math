module

public import OAI.NumberTheory.Langlands.AF.AFPair
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Natural transformations transport graphs

Criterion for a natural transformation to map one graph into
(or, if epic at the source object, onto) another.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AT

open scoped Ac

open bip

variable {C D : Ac} [Abel D] {F G : AF C D} (u : AT F G) {X Y : C}

lemma map_on_app (a : Mor X Y) (x) :
    G.map a (u.app X x) = u.app Y (F.map a x) := by
  rw [← Mor.seq_apply, ← u.natural, Mor.seq_apply]

lemma graphSb_inc (f : Mor (F X) (F Y)) (g : Mor (G X) (G Y)) :
    (u.app (bip X Y)).push (F.graphSb f) ≤ G.graphSb g ↔
      u.app X ≫ₐ g = f ≫ₐ u.app Y := by
  constructor
  · intro h
    apply Mor.ext
    intro x
    have hx := h ⟨F.pair x (f x), F.pair_mem_graphSb.mpr rfl, rfl⟩
    rw [Mor.seq_apply, Mor.seq_apply]
    rwa [AF.mem_graphSb, map_on_app, map_on_app, AF.fst_pair, AF.snd_pair] at hx
  · rintro h _ ⟨x, hx, rfl⟩
    rw [AF.mem_graphSb] at *
    rw [map_on_app, map_on_app, ← Mor.seq_apply, h, Mor.seq_apply, hx]

lemma graphSb_eq (f : Mor (F X) (F Y)) (g : Mor (G X) (G Y)) (hu : (u.app X).Epic)
    (h : u.app X ≫ₐ g = f ≫ₐ u.app Y) :
    (u.app (bip X Y)).push (F.graphSb f) = G.graphSb g := by
  refine le_antisymm ((u.graphSb_inc f g).mpr h) ?_
  intro z hz
  rw [AF.mem_graphSb] at hz
  obtain ⟨x, hx⟩ := hu (G.map fst z)
  refine ⟨F.pair x (f x), F.pair_mem_graphSb.mpr rfl, G.pair_ext ?_ ?_⟩
  · rw [map_on_app, AF.fst_pair, hx]
  · rw [map_on_app, AF.snd_pair, ← Mor.seq_apply, ← h, Mor.seq_apply, hx, hz]

end OAI.NumberTheory.Langlands.AT

namespace OAI.NumberTheory.Langlands

open scoped Ac

lemma AF.graphSb_as_ker {C D : Ac} [Abel D] (F : AF C D) {X Y : C} (a : Mor (F X) (F Y)) :
    F.graphSb a = ((F.map bip.fst ≫ₐ a) - F.map bip.snd).ker := by
  ext
  rw [AF.mem_graphSb, Mor.mem_ker, Mor.sub_apply, Mor.seq_apply, sub_eq_zero]

end OAI.NumberTheory.Langlands
