module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Fabric
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Ignition
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.DriftInvariant

/-!
# PG via exemplars
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I}
variable {p : Lamps M} {S T : Finset ℕ} {x y : Qty}
variable {X Y X' Y' : Batch M.N} {a b : ℝ}
variable [Serre.Available.{0}] {Z : Type} {r : Recipe s.U p Z} {z : Z} {t δ : ℝ}

theorem Physical.back (h : Fabric s p S T) (d : Drifts s r S T x y)
    (e : Beat M s S T x y a b X Y) (e' : Beat M s S T x y a b X' Y')
    (g : Physical X' Y' (r.k (x+y) _ z) t δ) :
    Physical X Y (r.k (x+y) _ z) t δ := by
  unfold Physical
  rw [e.lenX_eq h e', e.lenY_eq h e']
  refine Cushion.back_drift h.bright g fun r₀ hr₀ => ?_
  obtain ⟨u, v, fu, fv, mov⟩ := d.move e e' _ hr₀
  exact ⟨_, _, u, v, fu, fv, mov z⟩

theorem PG.via (h : Fabric s p S T) (d : Drifts s r S T x y)
    (pay : ∀ a b : ℝ, 0 < a → 0 < b → ∃ X Y, Beat M s S T x y a b X Y ∧
      Physical X Y (r.k (x+y) _ z) t δ) :
    PG s r z S T x y t δ := by
  intro a b X Y ha hb e
  obtain ⟨_, _, e', g⟩ := pay _ _ ha hb
  exact g.back h d e e'


theorem Burner.pg (h : Fabric s p S T) (d : Drifts s r S T x y)
    (ht : 0 < t) (f : Burner s r z S T x y t δ) :
    PG s r z S T x y t δ := by
  refine PG.via h d fun a b ha hb => ?_
  obtain ⟨X, Y, e, flame⟩ := f _ _ ha hb
  exact ⟨X, Y, e, flame.cushion h.bright (e.lined h) (mul_pos ht ((e.lenY h).2 hb))⟩

theorem Physical.mono {U : UFrame I} {K : Sb (meal U p (X.mul Y))}
    (g : Physical X Y K t δ) {t' δ'} (ht' : 0 ≤ t') (ht : t' ≤ t) (hδ : δ ≤ δ') :
    Physical X Y K t' δ' := by
  have pX := (len _).nonneg (meal U p X)
  have pY := (len _).nonneg (meal U p Y)
  have w := Cushion.reduce g (mul_nonneg ht' pY)
    (mul_le_mul_of_nonneg_right ht pY)
  intro A
  exact (w A).trans (by gcongr)

theorem PG.mono (g : PG s r z S T x y t δ)
    {t' δ'} (ht' : 0 ≤ t') (ht : t' ≤ t) (hδ : δ ≤ δ') :
    PG s r z S T x y t' δ' := by
  intro a b X Y ha hb e
  exact (g ha hb e).mono ht' ht hδ

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
