module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Goal
public import OAI.NumberTheory.Langlands.DG.Full
public import OAI.NumberTheory.Langlands.TriCat.StableImage

import OAI.NumberTheory.Langlands.DG.Quasi

/-!
# Stability of gaps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory Supply PIT Filter
open scoped Ac

open DG

section
variable {C : Type} [Category.{0} C] [Preadditive C] [Linear ℚ C]
    {p q : C → Prop} {X : (cpx C).Obj}

lemma Built.mono (h : Built p X) (k : p ≤ q) : Built q X :=
  let ⟨Y,e,u⟩ := h
  ⟨Y,e,fun i => k _ (u i)⟩

lemma Built.iso (h : Built p X) {Y : (cpx C).Obj} (e : X ≅ Y) : Built p Y :=
  let ⟨Z,⟨f⟩,u⟩ := h
  ⟨Z,⟨e.symm ≪≫ f⟩,u⟩

lemma Built.cells (h : ∀ i, p (X.cell i)) : Built p X :=
  ⟨_, ⟨.refl X⟩, h⟩

lemma stable_built (p : C → Prop) : (cpx C).triCat.Stable (Built p) := by
  let F := cpx.map (FullDom.inc p)
  have : F.h.Full := (cpx.qff_map_inc p).full
  have e : Built p = F.h.essImage := by
    funext X
    apply propext
    constructor
    · rintro ⟨Y,⟨i⟩,h⟩
      exact ⟨cpx.scope p Y h,⟨i.symm⟩⟩
    · rintro ⟨Y,⟨i⟩⟩
      exact ⟨_,⟨i.symm⟩,cpx.cover_map_inc Y⟩
  rw [e]; exact F.exact.stable_essImage
end

section
variable {A : Face} {B : Crate A}

lemma stable_core_ex {C : TriCat.{0}} {g : (Col → ℚ) → C → Prop}
    (st : ∀ w, C.Stable (g w)) (anti : Antitone g) :
    C.Stable (fun X => ∃ w, B.Core w ∧ g w X) where
  zero := let ⟨w,h⟩ := B.core_exists; ⟨w,h,(st w).zero⟩
  left t := by
    rintro ⟨w,h,x⟩ ⟨v,k,y⟩
    exact ⟨_,h.min k,(st _).left t (anti inf_le_left _ x) (anti inf_le_right _ y)⟩
  mid t := by
    rintro ⟨w,h,x⟩ ⟨v,k,y⟩
    exact ⟨_,h.min k,(st _).mid t (anti inf_le_left _ x) (anti inf_le_right _ y)⟩
  right t := by
    rintro ⟨w,h,x⟩ ⟨v,k,y⟩
    exact ⟨_,h.min k,(st _).right t (anti inf_le_left _ x) (anti inf_le_right _ y)⟩

lemma merge_core {J : Type} [Finite J] {g : (Col → ℚ) → J → Prop}
    (anti : Antitone g) (h : ∀ j, ∃ w, B.Core w ∧ g w j) :
    ∃ w, B.Core w ∧ ∀ j, g w j := by
  classical
  let := Fintype.ofFinite J
  suffices k : ∀ S : Finset J, ∃ w, B.Core w ∧ ∀ j ∈ S, g w j by
    obtain ⟨w,hw,m⟩ := k .univ
    exact ⟨w,hw,fun j => m j (Finset.mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨w,hw⟩ := B.core_exists
    exact ⟨w,hw,by simp⟩
  | @insert j S _ ih =>
    obtain ⟨w,hw,m⟩ := ih
    obtain ⟨v,hv,n⟩ := h j
    refine ⟨_,hw.min hv,fun _ hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact anti inf_le_right _ n
    exact anti inf_le_left _ (m _ hj)
end

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
  {A : Face} {D : DGCat.{0}} [Stable D]
variable {U : UFrame I} {r : Region M} {p : Grain M.N → Prop}

lemma HighCells.down {w w' : Col → ℚ} {X : (cpx (Yard U v r p)).Obj}
    (h : HighCells w X) (le : w' ≤ w) : HighCells w' X :=
  h.mono (fun _ => le_trans le)

lemma stable_gapped (B : Crate A) :
    (seq ⤇ cpx (Yard U v r p)).triCat.Stable (Gapped B) := by
  refine stable_core_ex ?_ ?_
  · intro w
    apply TriCat.stable_forall
    intro n
    exact (stable_built _).comap (vert _ (K := seq) n).exact
  · exact fun _ _ h _ hx n => HighCells.down (hx n) h

namespace Crate
variable (B : Crate A) {P : Price D.triCat}
  (j : Enh (cpx (B.cells H v)) D)

lemma stable_scripts (dc : P.DirectComplete) :
    (seq ⤇ cpx (B.cells H v)).triCat.Stable (B.scripts P j) :=
  (stable_gapped B).and (Price.stable_pres dc)

lemma highCells (X : (cpx (B.cells H v)).Obj) : ∃ w, B.Core w ∧ HighCells w X := by
  have h : ∃ w, B.Core w ∧ ∀ i, w ≤ (X.cell i).grain.width :=
    merge_core (fun _ _ e _ x => e.trans x)
      (fun i => ⟨_,core_width (X.cell i),le_rfl⟩)
  obtain ⟨w,hw,k⟩ := h
  exact ⟨_,hw,Built.cells k⟩

lemma gapped_stops {X : Diag seq (cpx (B.cells H v))} {n} (s : DG.seq.Stops n X) :
    Gapped B X := by
  have h : ∃ w, B.Core w ∧ ∀ i : Fin (n+1), HighCells w (X.ob i) :=
    merge_core (fun _ _ e _ x => HighCells.down x e) (fun _ => B.highCells _)
  obtain ⟨w,hw,k⟩ := h
  refine ⟨w,hw,fun i => ?_⟩
  induction i with
  | zero => exact k 0
  | succ i ih =>
    by_cases hi : n ≤ i
    · have := s i hi
      exact ih.iso (asIso (X.step i))
    exact k ⟨_,by omega⟩

lemma scripts_stops (n : ℕ) (X : Diag seq (cpx (B.cells H v))) (s : DG.seq.Stops n X) :
    B.scripts P j X :=
  ⟨B.gapped_stops s, Price.pres_stops n X s⟩

end Crate

lemma Yard.liftQFF {q : Grain M.N → Prop} (k : p ≤ q) :
    (cpx.map (Yard.lift U v r k)).QFF := by
  intro X Y
  apply Chain.quasiIso_of_bijective
  constructor
  · intro _ _ h; exact h
  · intro x; exact ⟨x,rfl⟩

lemma HighCells.lift {w : Col → ℚ} {X : (cpx (Yard U v r p)).Obj}
    (h : HighCells w X) {q : Grain M.N → Prop} (k : p ≤ q) :
    HighCells w ((cpx.map (Yard.lift U v r k)).obj X) := by
  obtain ⟨Y,⟨e⟩,s⟩ := h
  exact ⟨_,⟨(cpx.map (Yard.lift U v r k)).h.mapIso e⟩,s⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
