module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Compact
public import OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Site.Iterate
public import OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Omega
public import OAI.NumberTheory.Langlands.DG.Has

/-! # Abstract sealing construction -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealCell

open CategoryTheory Limits DG Compact GermFamily

variable {T S D : DGCat.{0}} {K L : Shape}

abbrev key (x : Diag K T) : K ⟶ T.bar := x.barMap

theorem key_comp (F : Enh T S) (x : Diag K T) : key (F.comp x) = key x ≫ key F :=
  F.comp_barMap x

theorem key_pull (u : K ⟶ L) (x : Diag L T) : key (along u x) = u ≫ key x :=
  u.pull_barMap x

theorem key_inj : Function.Injective (@key T K) := DGCat.Obj.barMap_injective

abbrev run (u : K ⟶ T.bar) : Diag K T := along u T.eta

theorem key_run (u : K ⟶ T.bar) : key (run u) = u := u.barMap_eta

theorem run_key (x : Diag K T) : run (key x) = x := x.pull_eta

/-- Shapes for which we have transfer. -/
def Light (L : Shape) : Prop := ∃ G : Graph, G.shape = L ∧ Countable G.Obj ∧ Countable (Edges G)

namespace Site

variable (s : Site T.bar)

/-- At a boundary, possibly after replacing by an isomorphic boundary, lift a
permitted tile on the nose. -/
def Rich (p : Enh S T) : Prop :=
  ∀ i, Light (s.A i) → ∀ x : Diag (s.A i) S,
    ∃ x' : Diag (s.A i) S, Nonempty (x' ≅ x) ∧
      ∀ d : Diag (s.B i) T, s.ok i (key d) → along (s.tile i) d = p.comp x' →
        ∃ y, along (s.tile i) y = x' ∧ p.comp y = d

variable {s}

theorem of_saturates {p : Enh S T} {F : Enh D S}
    (h : s.Saturates (key F) (key p))
    (i) (x : Diag (s.A i) D) (d : Diag (s.B i) T) (ok : s.ok i (key d))
    (hx : along (s.tile i) d = p.comp (F.comp x)) :
    ∃ y, along (s.tile i) y = F.comp x ∧ p.comp y = d := by
  obtain ⟨u,hu,eu⟩ := h i (key d) ok (key x) (by
    rw [← Category.assoc,← key_comp,← key_comp, ← hx,key_pull])
  refine ⟨run u,key_inj ?_,key_inj ?_⟩
  · rw [key_pull,key_comp,key_run,hu]
  · rw [key_comp,key_run,eu]

structure Fuel : Prop where
  diags {C : DGCat.{0}} : Stable C → ∀ K, Nonempty (Diag K C)
  witness {D S : DGCat.{0}} [Stable D] [Stable S] {K} (F : Enh D S)
      (x : Diag K D) : Nonempty (StrictWitness F (F.comp x))

variable (fuel : Fuel) {L : Stages ⥤ Shape}
  [Stable S] (p : Enh S T) (c : Cocone L) (hc : IsColimit c)
  (d : Diag c.pt S) (h : Universal d)
  {M : Stages → DGCat.{0}} [∀ i, Stable (M i)]
  (F : ∀ i, Enh (M i) S) (x : ∀ i, Diag (L.obj i) (M i))
  (hx : ∀ i, (F i).comp (x i) = along (c.ι.app i) d)

include fuel hc h hx in
theorem factor (V : Shape) (light : Light V) (b : Diag V S) :
    ∃ i y, Nonempty ((F i).comp y ≅ b) := by
  let w (i) : StrictWitness (F i) (along (c.ι.app i) d) := Classical.choice (by
    rw [← hx i]
    exact fuel.witness ..)
  obtain ⟨G,rfl,_,_⟩ := light
  exact (diagrams fuel.diags Filter.eventually_ge_atTop c hc d h F w G b).exists

include fuel hc h hx in
theorem rich_of (sat : ∀ i, s.Saturates (key (F i)) (key p)) : s.Rich p := by
  intro j light b
  obtain ⟨i,y,e⟩ := factor fuel c hc d h F x hx _ light b
  exact ⟨_,e,of_saturates (sat i) j y⟩

end Site
end OAI.NumberTheory.Langlands.LatticeModifications.SealCell
