module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Spectator.Formula
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Periscope

/-!
# Arrows between spectator sources in the expanded system

Compatibility of their observations, also giving an obstruction
to such arrows coming from the old system. This is to help assess
non-vacuity of the system expansions in Paper 4.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Spectator

open scoped Ac
open Pair ActionA

variable {D D' E E' S : Ac.{0}} {Γ : AF D E} {Γ' : AF D' E'}

section

variable {a b : D} {A B : E}

/-- Observation of an arrow in specified frames. -/
def observation (e : IsoA A (Γ a)) (d : IsoA B (Γ b)) (u : Mor a b) : Mor A B :=
  e.hom ≫ₐ Γ.map u ≫ₐ d.inv

lemma observation_eq_iff (e : IsoA A (Γ a)) (d : IsoA B (Γ b)) (u : Mor a b) (g : Mor A B) :
    observation e d u = g ↔ e.hom ≫ₐ Γ.map u = g ≫ₐ d.hom := by
  rw [observation, ← Mor.seq_assoc]
  exact d.symm.seq_hom_eq_iff

lemma observation_via {j : AF D D'} {ℓ : AF E E'}
    (R : AI (Γ.seq ℓ) (j.seq Γ'))
    (e : IsoA A (Γ a)) (d : IsoA B (Γ b)) (u : Mor a b) :
    observation (via R e) (via R d) (j.map u) = ℓ.map (observation e d u) := by
  change (ℓ.map _ ≫ₐ _) ≫ₐ (j.seq Γ').map u ≫ₐ _ ≫ₐ ℓ.map _ = _
  rw [Mor.seq_assoc, ← raₐ% R.natural, IsoA.hom_inv_seq,
    observation, AF.seq_map, ℓ.map_seq, ℓ.map_seq]

end

variable [Tensor S] {X a b : S} {w : AF S D} {W : D} {F : AF S E}
  {e : IsoA (F X) (Γ W)}
  {r : ∀ b : S, IsoA (F (X ⊗ₒ b)) (Γ (w b))}

lemma Represents.observation_act
    {x : ActionA D S} {y : ActionA E S} {β : AI w (x.left W)}
    {m : x.ModData y Γ} {z : (regular S).ModData y F}
    (h : Represents β m z e r)
    (u : Mor (x W a) (x W b)) :
    let t : Periscope F x y W := ⟨Γ, X, e, m⟩
    observation (r a) (r b) ((β.app a).hom ≫ₐ u ≫ₐ (β.app b).inv) =
      observation (t.go z a) (t.go z b) u := by
  intro t
  have eq (b) : t.go z b = (r b).trans (Γ.iso (β.app b)) :=
    IsoA.ext (h b).symm
  rw [eq a, eq b, observation, Γ.map_seq, Γ.map_seq, observation]
  simp only [IsoA.trans_hom, IsoA.trans_inv, Mor.seq_assoc]
  rfl

/-- If at a single observation functor, on the acted objects,
we observe an arrow not in the old coefficient image, we get an
arrow not in the old image at the level of records. -/
lemma Represents.more_arrows
    {j : AF D D'} {ℓ : AF E E'} {v : Variant F ℓ}
    {R : AI (Γ.seq ℓ) (j.seq Γ')}
    {x : ActionA D' S} {y : ActionA E' S} {β : AI (w.seq j) (x.left (j W))}
    {m : x.ModData y Γ'} {z : (regular S).ModData y v.af}
    (h : Represents β m z (via R e) (fun b => via R (r b)))
    (u : Mor (x (j W) a) (x (j W) b))
    (new :
      let t : Periscope v.af x y (j W) := ⟨Γ', X, via R e, m⟩
      ∀ f, ℓ.map f ≠ observation (t.go z a) (t.go z b) u) :
    ∃ g : Mor (j (w a)) (j (w b)), ∀ f, j.map f ≠ g := by
  refine ⟨(β.app a).hom ≫ₐ u ≫ₐ (β.app b).inv, fun f eq => ?_⟩
  apply new (observation (r a) (r b) f)
  rw [← observation_via R, eq]
  exact h.observation_act u

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Spectator
