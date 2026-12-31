module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Ratio.Ratios
public import OAI.NumberTheory.Langlands.LatticeModifications.Fixed
import OAI.NumberTheory.Langlands.LatticeModifications.Step.Idxs.Depth
import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect

/-!
# Grid of fixed pairs lifting to each term

The selection of labels in `entry` has the correct endpoint. Over
the torus, these pairs lie on the corresponding term (check the map
on lattice gaps). Therefore they lift to sections of any witnessing
tower.
-/

noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fix.Ratio
open AG Space Step Corr Finset

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [ZeroCast K p] [PerfectRing K p]
    {n : ℕ} {E : Type} (x y : Step n E) (t : Bool)

@[expose] public section

abbrev Row (i : Fin n) := (a : ↥(center x y t i)) × ↥(fiber x y t i a)

abbrev Slot := (i : Fin n) × Row x y t i

namespace Slot
variable {x y t} (s : Slot x y t)

abbrev i : Fin n := s.1

abbrev a : Fin n := s.2.1

abbrev b : Fin n := s.2.2

/-- Coordinate for side d of y. -/
def col (d : Bool) : Fin n := if t = d then s.a else s.b

lemma col_main : s.col t = s.a := ite_eq_left rfl

lemma col_other : s.col (!t) = s.b := ite_eq_right (by simp)

abbrev j := s.col false

abbrev k := s.col true

abbrev l := fourth x y s.i s.j s.k

def cost : Frac n E ℚ := full x s.i * basePrice x y t s.i s.a s.b

end Slot
end

namespace Slot
variable {x y t} (s : Slot x y t)

lemma a_mem : s.a ∈ center x y t s.i := s.2.1.2

lemma b_mem : s.b ∈ fiber x y t s.i s.a := s.2.2.2

lemma a_eq : s.a = if t then s.k else s.j := by cases t <;> rfl

lemma b_eq : s.b = if t then s.j else s.k := by cases t <;> rfl

lemma ext {r s : Slot x y t} (hi : r.i = s.i) (hj : r.j = s.j) (hk : r.k = s.k) :
    r = s := by
  have ha : r.a = s.a := by rw [a_eq, hk, hj, ← a_eq]
  have hb : r.b = s.b := by rw [b_eq, hk, hj, ← b_eq]
  rcases r with ⟨i, ⟨a,h⟩, ⟨b,e⟩⟩
  rcases s with ⟨i', ⟨a',h'⟩, ⟨b',e'⟩⟩
  change i = i' at hi
  change a = a' at ha
  change b = b' at hb
  subst i' a' b'
  rfl

end Slot

public lemma entry_eq_sum (i j k l : Fin n) :
    entry x y t i j k l = full y k * full x l *
      ∑ s : Slot x y t, if (s.i = i ∧ s.j = j) ∧ s.k = k ∧ s.l = l then s.cost⁻¹ else 0 := by
  simp only [entry]
  set a := if t then k else j
  set b := if t then j else k
  split
  next h =>
    let s : Slot x y t := ⟨i, ⟨_,h.1⟩, ⟨_,h.2.1⟩⟩
    have sj : s.j = j := by cases t <;> rfl
    have sk : s.k = k := by cases t <;> rfl
    have sl : s.l = l := by rw [Slot.l, sj, sk]; exact h.2.2
    rw [Fintype.sum_eq_single s, ite_eq_left ⟨⟨rfl,sj⟩,sk,sl⟩, div_eq_mul_inv]
    · rfl
    · intro r hr
      exact ite_eq_right (fun e => hr (Slot.ext e.1.1 (e.1.2.trans sj.symm) (e.2.1.trans sk.symm)))
  next h =>
    rw [sum_eq_zero, mul_zero]
    intro s _
    refine ite_eq_right ?_
    rintro ⟨⟨rfl,rfl⟩, rfl, rfl⟩
    apply h
    dsimp only [a,b]
    rw [← s.a_eq, ← s.b_eq]
    exact ⟨s.a_mem, s.b_mem, rfl⟩

variable {x y t} (hx : x.rank = 1) (hy : y.rank = 1) (hf : x.factor = y.factor)

lemma path_depth (i j) : (path hx hy i j).depth 1 = x.delta {i} := by
  erw [path, Idxs.depth_join_left _ _ le_rfl]
  exact Idxs.wt_singleton _ _

lemma path_wt (i j) : (path hx hy i j).wt = x.delta {i} + y.delta {j} := by
  erw [path, Idxs.wt_join, Idxs.wt_singleton, Idxs.wt_singleton]
  rfl

namespace Slot
variable (s : Slot x y t)

/-- Off interchange, each y side has its own center. -/
lemma col_mem (hne : s.j ≠ s.k) (d : Bool) : s.col d ∈ center x y d s.i := by
  by_cases h : d = t
  · rw [h, s.col_main]; exact s.a_mem
  · have hd : d = !t := by cases d <;> cases t <;> first | rfl | contradiction
    rw [hd, s.col_other, center_not]
    have e : s.b ≠ s.a := by
      cases t
      · exact hne.symm
      · exact hne
    exact (mem_insert.mp s.b_mem).resolve_left e

include hf in
lemma weights : (path hx hy s.i s.j).wt = (path hy hx s.k s.l).wt := by
  classical
  rw [path_wt, path_wt, l, fourth]
  by_cases h : s.j = s.k
  · rw [ite_eq_left h, h, add_comm]
  rw [ite_eq_right h]
  by_cases e : x.down = y.down
  · have hk : s.k = s.i := by simpa [center, thin, e] using s.col_mem h true
    have hd : x.delta = y.delta := by funext I f m; simp [delta,hf,e]
    rw [hk, ite_eq_left e, hd]
  · have hj : s.j = s.i := by simpa [center, thin, e] using s.col_mem h false
    have hd (I) : x.delta I = -y.delta I := by
      have e' : x.down = !y.down := by cases d : x.down <;> simpa [d] using e
      funext f m
      cases d : y.down <;> simp [delta,hf,e',d,apply_ite Neg.neg]
    rw [ite_eq_right e, hj, hd, hd, neg_add_cancel, add_neg_cancel]

/-- Level at each corner (side d, true for start). -/
@[expose] public def height (d start : Bool) : E → Fin n → ℤ :=
  (if d then 0 else x.delta {s.i}) + (if start then 0 else y.delta {s.col d})

include hf in
lemma allowance (r : Fin n) :
    s.height (!(cut y t)) (!y.down) y.factor r ≤
      (if x.down = cut y t then 1 else 0) + s.height (cut y t) y.down y.factor r := by
  classical
  have ha := s.a_mem
  cases t <;> cases dx : x.down <;> cases dy : y.down <;>
    simp [cut, height, dy, dx, col, delta, hf, center, thin] at ha ⊢ <;> omega

variable [Finite E]

include hf

public def place : torus p K n E ⟶ pair p K [x,y] [y,x] :=
  pair.lift (fixedChain p K (path hx hy s.i s.j)) (fixedChain p K (path hy hx s.k s.l))
    (by rw [fixedChain_src, fixedChain_src])
    (by rw [fixedChain_tgt, fixedChain_tgt, s.weights hx hy hf])

public lemma place_fst :
    s.place p K hx hy hf ≫ pair.fst .. = fixedChain p K (path hx hy s.i s.j) := pair.lift_fst ..

public lemma place_snd :
    s.place p K hx hy hf ≫ pair.snd .. = fixedChain p K (path hy hx s.k s.l) := pair.lift_snd ..

public lemma place_rs :
    s.place p K hx hy hf ≫ Recipe.rs .. =
      fixedChain p K (Idxs.singleton _ (mark hx s.i)) := by
  rw [Recipe.rs, ← Category.assoc, place_fst]
  apply chain.hom_ext_of_le
  intro m hm
  erw [Category.assoc, chain.left_vertex hm, fixedChain_vertex, fixedChain_vertex]
  erw [path, Idxs.depth_join_left _ _ hm]

public lemma corner (d start : Bool) :
    s.place p K hx hy hf ≫ pair.side p K x y d ≫ chain.slot p K y start =
      splitMap p K (s.height d start) := by
  cases d <;> cases start <;>
    simp only [pair.side, chain.slot, height, Bool.false_eq_true, ↓reduceIte,
      Category.assoc, add_zero, zero_add] <;> rw [← Category.assoc]
  · erw [place_fst, chain.right_tgt, fixedChain_tgt, path_wt]
  · erw [place_fst, chain.right_src, fixedChain_vertex, path_depth]
  · erw [place_snd, chain.left_tgt, fixedChain_vertex, path_depth]
  · erw [place_snd, chain.left_src, fixedChain_src]

open pair

lemma pen_level (d start : Bool) {A : CommAlgCat.{0} K} [PerfectRing A p] (L : Lines p n E A) :
    (pen p K x y d start).atPt ((s.place p K hx hy hf).app L.pt) =
      Fix.split (s.height d start) L y.factor := by
  simp only [pen, ← Space.comp_app, corner, splitMap_pt]
  exact lat.lattice_pt _

lemma fits {A : CommAlgCat.{0} K} [PerfectRing A p] (u : torus p K n E A) :
    shrinkBy (if x.down = cut y t then 1 else 0)
      ((pen p K x y (cut y t) y.down).atPt ((s.place p K hx hy hf).app u)) ≤
    (pen p K x y (!(cut y t)) (!y.down)).atPt ((s.place p K hx hy hf).app u) := by
  obtain ⟨L,rfl⟩ := Lats.pt_bijective.2 u
  rw [pen_level, pen_level, Fix.split, Fix.split, Lat.shrink_diag]
  intro v hv r
  have hr := hv r
  simp only [twistLines, ← shrinkBy_add] at hr ⊢
  exact shrinkBy_anti (L (y.factor,r)) (s.allowance hf r) hr

lemma vanishes {A : CommAlgCat.{0} K} [PerfectRing A p] (u : torus p K n E A) :
    (blot p K x y (cut y t)).eval ((s.place p K hx hy hf).app u) = 0 := by
  let z := (s.place p K hx hy hf).app u
  change (dab p K x y (cut y t)).appL z = 0
  apply LinearMap.ext
  intro a
  obtain ⟨v,rfl⟩ : ∃ v, writePage (cut y t) z v = a :=
    GhostSystem.Lat.surj_proj _ _ _ _ _
  change (dab _ _ _ _ _).app z (writePage _ _ _) = 0
  rw [dab_writePage]
  apply GhostSystem.Lat.proj_zero
  have h := (Lat.shrink_le _ _ _).mp (s.fits p K hx hy hf u) v.1 v.2
  change ink p x _ • v.1 ∈ _
  by_cases d : x.down = cut y t <;> simpa [d,ink,Nat.cast_smul_eq_nsmul] using h

public lemma lifts {X : Space K} [Zariski X] {f : X ⟶ pair p K [x,y] [y,x]}
    (h : Recipe.Cuts f (cut y t)) :
    ∃ g, g ≫ f = s.place p K hx hy hf := by
  choose g e using show ∀ (A : CommAlgCat.{0} K) (_ : PerfectRing A p)
      (u : torus p K n E A), ∃ v, f.app v = (s.place p K hx hy hf).app u by
    intro A _ u
    obtain ⟨v,_,hv⟩ := (h A).2.2 (s.vanishes p K hx hy hf u)
    exact ⟨v,hv⟩
  have : Zariski (pair p K [x,y] [y,x]) := by unfold pair; infer_instance
  refine ⟨PerfectLocal.lift p (fun u => g _ inferInstance u) ?_, PerfectLocal.hom_ext p ?_⟩
  · intro A B _ _ φ u
    apply (h B).2.1 trivial trivial
    rw [e, Space.Hom.naturality, f.naturality, e]
  · intro A _ u
    rw [Space.comp_app, PerfectLocal.lift_app, e]

end OAI.NumberTheory.Langlands.LatticeModifications.Fix.Ratio.Slot
