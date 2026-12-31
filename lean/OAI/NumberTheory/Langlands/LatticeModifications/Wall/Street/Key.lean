module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Door
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.ChartedClosedPts
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.LatticeModifications.Affine

/-!
# Uniqueness of the chosen finite jet
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

section
variable {K : Type} [Field K] [IsAlgClosed K] [ChartedAPI K]

lemma ext_home {X Y : Space K} (hx : Charted X) (hy : Separated (toPt Y))
    {f g : X ⟶ Y} (e : ∀ x : X (.of K K), f.app x = g.app x) : f = g := by
  apply hy.ext_dense_rat hx.reduced (s := Set.univ) _ (fun x _ => e x)
  rw [Set.image_univ, dense_iff_inter_open]
  intro U ho hn
  obtain ⟨x,hx⟩ := hx.exists_ratPt ho.isLocallyClosed hn
  exact ⟨_, hx, x, rfl⟩

end

lemma door_sep (R : Roster) (k : ℕ∞) : Separated (toPt (Door R k)) :=
  ((jet.isAffine ..).affine IsAffine.pt _).separated

variable [ChartedAPI R.k] {X : Space R.k} {k : ℕ∞}
 {i : R.I} {D : Setting R} {O : Layer S} {r : Reading D O} {aim : D.Stone → R.JAll}
 {p : X ⟶ O.sp} {g g' : X ⟶ Door R k}

lemma Echo.unique (h : Echo i r aim p g) (h' : Echo i r aim p g')
    (hx : Charted X) (hl : Lit r p) : g = g' := by
  apply ext_home hx (door_sep ..)
  intro x
  obtain ⟨b,d,w,e⟩ := hl x
  obtain ⟨a,k,p⟩ := h x b d w e
  obtain ⟨a',k',p'⟩ := h' x b d w e
  rw [← p, ← p', Gauge.laurent_injective (k.trans k'.symm)]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
