module

public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb

/-!
# Galaxy: finite turn presentation

An abstract finite-extension credential between wire systems.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option autoImplicit false
variable {C : Ac} [Tensor C]

structure Galaxy (M E : WireSys C) where
  inc : M.Emb E
  n : ℕ
  twirl : Fin n → E.Emb E
  stable g : (twirl g).comp inc = inc
  whole : ∃ g, twirl g = .id E
  broad {X} (x : E.pred X) : ∃ y : M.pred X, inc y = Finset.univ.sup fun g => twirl g x
  read : Fin n → E.Emb E
  source g : (read g).comp (twirl g) = .id E

namespace Galaxy
variable {M E : WireSys C} (G : Galaxy M E) {X : C}

lemma stable_app (g) (y : M.pred X) : G.twirl g (G.inc y) = G.inc y := by
  rw [← WireSys.Emb.comp_app,G.stable]

lemma rotates (g) (x : E.pred X) : G.read g (G.twirl g x) = x := by
  rw [← WireSys.Emb.comp_app,G.source]; rfl

lemma stayed (g) (y : M.pred X) : G.read g (G.inc y) = G.inc y :=
  by simpa only [G.stable_app] using G.rotates g (G.inc y)

def hull (x : E.pred X) : M.pred X := (G.broad x).choose

lemma inc_hull (x : E.pred X) : G.inc (G.hull x) = Finset.univ.sup fun g => G.twirl g x :=
  (G.broad x).choose_spec

lemma contained (x : E.pred X) : x ≤ G.inc (G.hull x) := by
  rw [G.inc_hull]
  obtain ⟨g,r⟩ := G.whole
  exact Finset.le_sup_of_le (Finset.mem_univ g) (by rw [r]; exact le_rfl)

lemma left {x : E.pred X} {y : M.pred X} : G.hull x ≤ y ↔ x ≤ G.inc y := by
  rw [← G.inc.app_le_app]
  constructor
  · exact (G.contained x).trans
  · intro h
    rw [G.inc_hull]
    exact Finset.sup_le (fun g _ => ((G.twirl g).app_le_app.mpr h).trans
      (G.stable_app g y).le)

lemma hull_inc (y : M.pred X) : G.hull (G.inc y) = y :=
  le_antisymm (G.left.mpr le_rfl) (G.inc.app_le_app.mp (G.contained _))

lemma hull_bot : G.hull (⊥ : E.pred X) = ⊥ :=
  le_antisymm (G.left.mpr bot_le) bot_le

end Galaxy

end OAI.NumberTheory.Langlands.LatticeModifications
