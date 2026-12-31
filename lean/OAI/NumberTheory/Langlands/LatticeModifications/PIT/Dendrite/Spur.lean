module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Checks
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# One edge clears

Extracting units out of launches, and a single passage
to track chain-of-iso readouts.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite

open Cube Supply
open scoped Ac

lemma edgeBit (v : Vtx 1) : v = ⊥ ∨ v = ⊤ := by
  cases e : v 0
  · exact .inl (funext fun i => Subsingleton.elim (0:Fin 1) i ▸ e)
  · exact .inr (funext fun i => Subsingleton.elim (0:Fin 1) i ▸ e)

private lemma single (k) : Subsingleton (Layer 1 k) := by
  refine ⟨fun s t => ?_⟩
  obtain ⟨s, p⟩ := s
  obtain ⟨t, q⟩ := t
  rcases edgeBit s with rfl|rfl <;> rcases edgeBit t with rfl|rfl <;>
    first | rfl | simp [level] at p q; omega

private theorem monoEdge {C : Ac} [Abel C] {X : Vtx 1 → C}
    (f : ∀ s t, Edge s t → Mor (X s) (X t))
    (h : ∀ k, demand X f (fun _ => ⊤) (fun _ => ⊥) k ≤
              supply X f (fun _ => ⊤) (fun _ => ⊥) k)
    (u : Edge (⊥ : Vtx 1) ⊤) :
    (f ⊥ ⊤ u).IsIso := by
  have d : (diff X f 0).IsIso := by
    rw [Mor.isIso_iff, Mor.monic_iff_ker, Mor.epic_iff_range]
    have nil : diff X f 1 = 0 := by
      apply bipro.ext_in
      rintro ⟨v, e⟩
      rcases edgeBit v with rfl|rfl <;> simp [level] at e
    constructor
    · simpa [demand, supply, layerCut] using h 0
    · simpa [demand, supply, layerCut, nil] using h 1
  let s : Layer 1 0 := ⟨⊥, by simp [level]⟩
  let t : Layer 1 (0+1) := ⟨⊤, by simp [level]⟩
  have := single 0
  have := single (0+1)
  have a : (bipro.entry (diff X f 0) t s).IsIso :=
    (bipro.singleton _ s).inv_isIso.seq (d.seq (bipro.singleton _ t).hom_isIso)
  have p : sign s.val t.val = 1 := by simp [sign, parity, codim, s, t]
  rwa [entry_diff, inc_edge u, p, one_smul ℤ] at a

variable {I D ι : Type} {M : Machine I}

theorem oneArrow {r : Reader M D} {X : Board M D 1} (h : r.Exact X) :
    (r.map (X.obj ⊥) (X.obj ⊤) (X.map bot_le)).IsIso :=
  monoEdge _ h ⟨bot_le, by simp [codim]⟩

variable [AddCommGroup D] {e : Edict M D ι} {r : Reader M D}

structure Record (e : Edict M D ι) (r : Reader M D) where
  page : Passage M D
  basic : e.Basic
  checks : r.Checks e
  valid : page.Valid e
  reads : page.Reads r e.st e.head

theorem record (b : e.Basic) (v : r.Verified e) : Nonempty (Record e r) := by
  obtain ⟨a, h, k⟩ := v.via
  exact ⟨⟨a, b, v.toChecks, h, k⟩⟩

structure UnitEdge (z : Record e r) (p q : Sheet M.N D) (f : MX M p.box q.box) : Prop where
  source : Lit e.st e.head p
  target : Lit e.st e.head q
  pass : z.page.pass false p q f
  iso : (r.map p q f).IsIso

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite
