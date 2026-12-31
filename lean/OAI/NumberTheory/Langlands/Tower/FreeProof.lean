module

public import OAI.NumberTheory.Langlands.Tower.Free
import OAI.NumberTheory.Langlands.TowerPoint
import OAI.NumberTheory.Langlands.Tower.LaurentBase
import OAI.NumberTheory.Langlands.Tower.CloseGen.Closure

/-!
# Existence of a tower with splitting
-/

namespace OAI.NumberTheory.Langlands.Tower

open _root_.Polynomial

private theorem construct {C : Type} [NormedField C] [IsAlgClosed C] [IsUltrametricDist C]
    {S : Set C} (hc : IsClosed S)
    {A : Type} [CommRing A] {φ : S → A →+* C} (h : IsLaurent φ)
    {B : Type} [CommRing B] [Algebra A B] (g : SplitExtension A B) :
    ∃ T : Tower C S, Nonempty T.Cover := by
  classical
  obtain ⟨a, b, hab, ha⟩ := h.coord
  let z := algebraMap A B a
  have ex (x : Pt B φ) : x.eval z = x.base := (x.over _).trans (ha _)
  have bd := Pt.bounded g h.bounded
  have cn (c : C) : ∃ y, ∀ x : Pt B φ, c = x.eval y := by
    obtain ⟨d, hd⟩ := h.const c
    exact ⟨algebraMap A B d, fun x => ((x.over _).trans (hd _)).symm⟩
  have rg : Set.range (Subtype.val ∘ (Pt.base : Pt B φ → S)) = S := by
    rw [Set.range_comp, (Pt.surj g).range_eq]
    simp
  let R := CloseGen.algebra Pt.eval bd cn
  let T : Tower C S := {
    X := Pt B φ
    proj := Subtype.val ∘ Pt.base
    proj_range := rg
    proper := hc.isClosedEmbedding_subtypeVal.isProperMap.comp (Pt.proper g h.bounded h.cont)
    R := R
    proj_mem := CloseGen.of_eq Pt.eval (fun x => (ex x).symm)
    bdd := CloseGen.bounded Pt.eval bd
    uc := CloseGen.uniform Pt.eval Pt.uniform_eval
    closed := CloseGen.closed Pt.eval
    orbit := by
      intro f hf ε hε
      obtain ⟨d, hd⟩ := hf ε hε
      obtain ⟨p, pm, hp⟩ := g.orbitPolynomial d
      let q (y : C) := if hy : y ∈ S then p.map (φ ⟨y, hy⟩) else 0
      refine ⟨_, hd, q, ?_, p.natDegree, ?_⟩
      · intro i
        obtain ⟨n, P, e⟩ := h.laurent (p.coeff i)
        refine ⟨n, P, fun y hy => ?_⟩
        simpa only [q, dite_eq_left hy, coeff_map] using e ⟨y, hy⟩
      · intro y hy
        simp only [q, dite_eq_left hy]
        refine ⟨pm.map _, pm.natDegree_map _, fun c => (hp _ _).trans ?_⟩
        constructor
        · rintro ⟨w, hw, eq⟩
          exact ⟨⟨⟨y, hy⟩, w, hw⟩, rfl, eq⟩
        · rintro ⟨x, rfl, eq⟩
          exact ⟨x.eval, x.over, eq⟩
  }
  have unit : IsUnit z := (isUnit_iff_exists_inv.mpr ⟨_, hab⟩).map (algebraMap A B)
  exact ⟨T, ⟨{
    B := B
    root := g.root
    eval := Pt.eval
    coord := ⟨z, unit, ex⟩
    mem := fun d => CloseGen.of_eq Pt.eval (b := d) (fun _ => rfl)
    dense := fun hf => hf
  }⟩⟩

public theorem freeTheorem : FreeTheorem := by
  intro C _ _ _ _ S hc r R hr hs
  obtain ⟨A, _, _, _, _, φ, h⟩ := exists_laurent hr hs
  obtain ⟨B, _, _, g⟩ := exists_splitExtension A
  exact construct hc h g

end OAI.NumberTheory.Langlands.Tower
