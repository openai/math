module

public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesPair
public import OAI.NumberTheory.Langlands.ResidueBundle
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect

/-! # Rectangular coordinates on two-step pairs -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} (x y : Step n E)

/-- Endpoint of a one-step, true for starting vertex. -/
def chain.slot (i : Bool) : chain p k [x] ⟶ latSpace p k n E := if i then src .. else tgt ..

namespace pair
open chain

/-- Old (false) or new (true) y edge. -/
def side (new : Bool) : pair p k [x,y] [y,x] ⟶ chain p k [y] :=
  if new then snd .. ≫ left p k [y] [x] else fst .. ≫ right p k [x] [y]

/-- Scalar transporting from side `t` to opposite side. -/
def ink (t : Bool) : ℕ := if x.down = t then p else 1

variable {p k x y} {A : CommAlgCat.{0} k}

omit [Fact p.Prime] in
lemma ink_product (t : Bool) : ink p x t * ink p x (!t) = p := by
  cases t <;> cases h : x.down <;> simp [ink, h]

lemma bridge_src : side p k x y true ≫ slot p k y true =
    fst .. ≫ left p k [x] [y] ≫ src .. := condition_src.symm

lemma bridge_tgt : side p k x y false ≫ slot p k y false =
    snd .. ≫ right p k [y] [x] ≫ tgt .. := condition_tgt

lemma bridge (i : Bool) (a : pair p k [x,y] [y,x] A) :
    latSpace.Edge x ((side p k x y true ≫ slot p k y i).app a)
      ((side p k x y false ≫ slot p k y i).app a) := by
  cases i
  · rw [bridge_tgt]
    exact ((snd _ _ _ _ ≫ right p k [y] [x]).app a).edge_single
  · rw [bridge_src]
    exact ((fst _ _ _ _ ≫ left p k [x] [y]).app a).edge_single

variable [PerfectRing A p]

private lemma carriesInk (F : Bool → latSpace p k n E A)
    (h : latSpace.Edge x (F true) (F false)) (e : E) (t : Bool)
    {v} (hv : v ∈ (lat.lattice (F t e)).sub) :
    ink p x t • v ∈ (lat.lattice (F (!t) e)).sub := by
  by_cases he : e = x.factor
  · subst e
    have d : Lat.Down x.rank (lat.lattice (F x.down x.factor))
        (lat.lattice (F (!x.down) x.factor)) := by
      rw [← Lat.pt_down, lat.pt_lattice, lat.pt_lattice]
      cases hx : x.down
      · exact h.up hx
      · exact h.down hx
    unfold ink
    by_cases hx : x.down = t
    · subst t
      rw [ite_eq_left rfl]
      simpa only [Nat.cast_smul_eq_nsmul] using d.smul_mem hv
    · rw [ite_eq_right hx, one_smul]
      have : t = !x.down := by cases t <;> simp_all
      rw [this] at hv ⊢
      rw [Bool.not_not]
      exact d.le hv
  · have e' : F (!t) e = F t e := by
      cases t
      · exact h.inactive e he
      · exact (h.inactive e he).symm
    rw [e']
    exact nsmul_mem hv _

lemma ink_mem (i t : Bool) (e : E) (a : pair p k [x,y] [y,x] A)
    {v} (hv : v ∈ (lat.lattice ((side p k x y t ≫ slot p k y i).app a e)).sub) :
    ink p x t • v ∈ (lat.lattice ((side p k x y (!t) ≫ slot p k y i).app a e)).sub :=
  carriesInk (fun b => (side p k x y b ≫ slot p k y i).app a) (bridge i a) e t hv

end OAI.NumberTheory.Langlands.LatticeModifications.pair
