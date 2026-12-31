module

public import OAI.NumberTheory.Langlands.WireSys.Sub

/-!
# Availability of transverse projections

See Paper 2 ("Simultaneous projection"). Here the condition used:
a chosen projection, after fresh spectator, onto a given target size attains the
maximal possible rank on **every** input cut. We allow any chosen wire for target
(pre-spectator), and require wires of every nonnegative size.

Only one threshold at a time is asked for. A finite flag of thresholds can always
be treated by composing projections with fresh spectators, largest threshold first.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C]

class HasTransverse (S : WireSys C) : Prop where
  all_sizes : ∀ r : ℝ, 0 ≤ r → ∃ X : C, S.mass X = r
  projection (X Y : C) :
    ∃ (W : C) (f : Mor (X ⊗ₒ W) (Y ⊗ₒ W)), S.mass W = 1 ∧
      ∀ p : S.pred X, rk (S.map f (S.ten.cyl W p)) = min (rk p) (S.mass Y)

theorem exists_mass (S : WireSys C) [S.HasTransverse] (r : ℝ) (hr : 0 ≤ r) :
    ∃ X : C, S.mass X = r :=
  HasTransverse.all_sizes r hr

theorem transverse (S : WireSys C) [S.HasTransverse] (X Y : C) :
    ∃ (W : C) (f : Mor (X ⊗ₒ W) (Y ⊗ₒ W)), S.mass W = 1 ∧
      ∀ p : S.pred X, rk (S.map f (S.ten.cyl W p)) = min (rk p) (S.mass Y) :=
  HasTransverse.projection X Y

variable {S T : WireSys C}

theorem Emb.hasTransverse (e : S.Emb T) [T.HasTransverse] : S.HasTransverse where
  all_sizes r hr := by
    obtain ⟨X, h⟩ := T.exists_mass r hr
    exact ⟨X, (e.mass_eq X).trans h⟩
  projection X Y := by
    obtain ⟨W, f, hw, hf⟩ := T.transverse X Y
    refine ⟨W, f, (e.mass_eq W).trans hw, fun p => ?_⟩
    rw [← e.rk_app, e.app_map, e.app_cyl, hf, e.rk_app, e.mass_eq]

instance [S.HasTransverse] (U : S.Sub) : U.sys.HasTransverse :=
  U.incl.hasTransverse

/-- A cut comparing as an independent rectangle with every other cut. -/
def Flat (S : WireSys C) {X : C} (p : S.pred X) : Prop :=
  ∀ ⦃Y⦄ (q : S.pred Y), rk (S.ten.rect p q) = rk p * rk q

theorem flat_of_independent [S.Independent] {X : C} (p : S.pred X) : S.Flat p :=
  fun _ q => S.rk_rect p q

end OAI.NumberTheory.Langlands.WireSys

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C]

/-- Approximate transverse projection property, universal over systems inducing
the given wire mass function, even the non-independent ones (there, asserted
on flat input). -/
def UniversalApproxTransverse (r : C → ℝ) : Prop :=
  ∀ (X Y : C) (w ε : ℝ), 0 < w → 0 < ε →
    ∃ (W : C) (f : Mor (X ⊗ₒ W) (Y ⊗ₒ W)), r W = w ∧
      ∀ S : WireSys C, S.mass = r → ∀ p : S.pred X, S.Flat p →
        (min (rk p) (r Y) - ε) * w ≤ rk (S.map f (S.ten.cyl W p))

/-- Exact universal transverse projections and richness of sizes. -/
structure UniversalTransverse (r : C → ℝ) : Prop where
  all_sizes : ∀ t : ℝ, 0 ≤ t → ∃ X : C, r X = t
  projection (X Y : C) :
    ∃ (W : C) (f : Mor (X ⊗ₒ W) (Y ⊗ₒ W)), r W = 1 ∧
      ∀ S : WireSys C, S.mass = r → ∀ p : S.pred X, S.Flat p →
        rk (S.map f (S.ten.cyl W p)) = min (rk p) (r Y)

theorem UniversalTransverse.hasTransverse {r : C → ℝ} (h : UniversalTransverse r)
    (S : WireSys C) [S.Independent] (hS : S.mass = r) : S.HasTransverse := by
  subst r
  refine ⟨h.all_sizes, fun X Y => ?_⟩
  obtain ⟨W, f, hw, hf⟩ := h.projection X Y
  exact ⟨W, f, hw, fun p => hf S rfl p (WireSys.flat_of_independent p)⟩

end OAI.NumberTheory.Langlands
