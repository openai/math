module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wire
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Insert.Bundle
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Pile
import OAI.NumberTheory.Langlands.LatticeModifications.ViewPile

/-!
# Sum of wires
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet
open Supply.Insert
open scoped Ac

variable {K N C : Ac.{0}} [Tensor K] [Tensor N] [Abel C] [Measured C]
  (G : Palet N C) (F : TFun K N)
variable {ι : Type} [Fintype ι] {X : ι → K} {Y : ι → N}

lemma full_groupMap {p : ∀ i, Mor (F (X i)) (Y i)}
    (h : ∀ i, G.Full (p i)) : G.Full (groupMap F p) := by
  have k := (G.piled_top (F.toAF.mapBipro (biproData X))).map (Q := biproData Y)
    (groupMap F p) p (incl_groupMap F p) (groupMap_proj F p)
  simp only [(h _).eq] at k
  exact k.unique (G.piled_top _)

lemma ker_groupMap (p : ∀ i, Mor (F (X i)) (Y i)) :
    G.Piled (F.toAF.mapBipro (biproData X)) (fun i => G.comap (p i) ⊥)
      (G.comap (groupMap F p) ⊥) :=
  (G.piled_bot (biproData Y)).comap _ _ (incl_groupMap F p) (groupMap_proj F p)

variable {G}

lemma Piled.dist_eq {P : BiproData Y} {a b} {A B : G.Cut P.obj}
    (h : G.Piled P a A) (k : G.Piled P b B) :
    dist A B = ∑ i, dist (a i) (b i) := by
  simp only [G.dist_eq, h.gap_eq k, k.gap_eq h, Finset.sum_add_distrib]

end OAI.NumberTheory.Langlands.LatticeModifications.Palet

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove.Wire
open Filter Topology Supply Vacuum Dust
open scoped Ac

variable {s : Stove} {M : s.Press} {ι : Type} [Fintype ι]

def bundle (X : ι → s.Wire) : s.Wire where
  v := bipro fun i => (X i).v
  a := bipro fun i => (X i).a
  b k := bipro fun i => (X i).b k
  p := Insert.groupMap s.F fun i => (X i).p
  q k := Insert.groupMap (s.J k) fun i => (X i).q k

variable {X : ι → s.Wire} {e : ι → s.ι → ℝ}

lemma Full.bundle (h : ∀ i, (X i).Full) : (bundle X).Full :=
  ⟨s.G.full_groupMap _ fun i => (h i).a,
   (eventually_all.mpr fun i => (h i).b).mono fun k z => (s.c k).full_groupMap _ z⟩

lemma Shows.bundle (h : ∀ i, (X i).Shows M (e i)) :
    (bundle X).Shows M (fun k => ∑ i, e i k) := by
  choose t v d using h
  refine ⟨_, Mirror.Press.View.piled (s' := fun k i => t i k) v
    (fun _ => s.D.comap _ (s.D.bot _)) (s.G.ker_groupMap ..)
    (fun _ => Palet.compiled ..), ?_⟩
  filter_upwards [eventually_all.mpr d] with k z
  have a := (Palet.compiled (s.J k).toAF (fun i => t i k)).dist_eq
    ((s.c k).ker_groupMap (s.J k) (fun i => (X i).q k))
  apply le_trans (div_le_div_of_nonneg_right a.le (s.c k).pos.le)
  simp only [div_eq_mul_inv, Finset.sum_mul] at z ⊢
  exact Finset.sum_le_sum fun i _ => z i

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove.Wire
