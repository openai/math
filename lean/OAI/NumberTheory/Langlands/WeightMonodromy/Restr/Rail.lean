module

public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.Win.WinLaw

/-!
# Horizontal strips

We select two addresses and consider the nodes with only these coordinates
nonzero. This presents a node as an interval. Subdivide a large interval by a
uniform mesh; by Chinese remainder this splits the slab or box.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

open scoped Ac

structure Rail (A : Type) where
  a : A
  b : A
  ne : a ≠ b
  N : ℕ
  h : ℝ
  pos : 0 < h

namespace Rail

variable {A : Type} (r : Rail A)

open Classical

def node (s t : ℝ) (c : A) : ℝ :=
  (if c = r.a then -s else 0) + if c = r.b then t else 0

@[simp] theorem node_a (s t) : r.node s t r.a = -s := by simp [node, r.ne]
@[simp] theorem node_b (s t) : r.node s t r.b = t := by simp [node, r.ne.symm]

theorem node_same (s s' t) {c : A} (hc : c ≠ r.a) :
    r.node s t c = r.node s' t c := by simp [node, hc]

theorem width_node [Fintype A] (s t) : width (r.node s t) = t - s := by
  simp [width, node, Finset.sum_add_distrib, sub_eq_add_neg, add_comm]

theorem width_nonneg [Fintype A] {s t} (le : s ≤ t) : 0 ≤ width (r.node s t) := by
  simpa [width_node]

theorem node_mono {s s' t t'} (lo : s' ≤ s) (hi : t ≤ t') :
    r.node s t ≤ r.node s' t' := by
  intro c
  unfold node
  split_ifs <;> linarith

theorem sup_node {s t u} (lo : s ≤ t) (hi : t ≤ u) :
    r.node s t ⊔ r.node t u = r.node s u := by
  funext c
  rw [Pi.sup_apply]
  by_cases hc : c = r.a
  · simpa [hc] using lo
  · rewrite [node_same r s t u hc]
    exact sup_eq_right.mpr (by simp [node, hc]; split <;> linarith)

theorem inf_node {s t u} (lo : s ≤ t) (hi : t ≤ u) :
    r.node s t ⊓ r.node t u = r.node t t := by
  funext c
  rw [Pi.inf_apply]
  by_cases hc : c = r.a
  · simpa [hc] using lo
  · rw [node_same r s t t hc, inf_eq_left]
    exact r.node_mono le_rfl hi c

def x (i : ℕ) : ℝ := i * r.h

theorem mono : Monotone r.x :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) r.pos.le

@[simp] theorem zero : r.x 0 = 0 := by simp [x]
theorem nonneg (i) : 0 ≤ r.x i := r.zero.symm.trans_le (r.mono (Nat.zero_le _))
theorem step (i) : r.x (i+1) = r.x i + r.h := by simp [x, add_mul]

def H : ℝ := r.x r.N
def big := r.node 0 r.H
def strip (i : Fin r.N) := r.node (r.x i) (r.x (i+1 : ℕ))
def rest (k : ℕ) := r.node (r.x k) r.H

theorem strip_le_big (i) : r.strip i ≤ r.big :=
  r.node_mono (r.nonneg i) (r.mono i.isLt)
theorem rest_le_big (k) : r.rest k ≤ r.big :=
  r.node_mono (r.nonneg k) le_rfl

variable [Fintype A]

theorem width_big : width r.big = r.H := by simp [big, width_node]
theorem width_strip (i) : width (r.strip i) = r.h := by simp [strip, width_node, step]
theorem big_nonneg : 0 ≤ width r.big := r.width_nonneg (r.nonneg r.N)
theorem strip_nonneg (i) : 0 ≤ width (r.strip i) := (r.width_strip i).symm ▸ r.pos.le
theorem rest_nonneg {k} (hk : k ≤ r.N) : 0 ≤ width (r.rest k) :=
  r.width_nonneg (r.mono hk)

variable {C : Ac} [Abel C] [Measured C]

/-- Length and CRT toy abstraction (internal to this proof). -/
structure Mosaic (A : Type) [Fintype A] (C : Ac) [Abel C] [Measured C] where
  obj : (A → ℝ) → C
  shrink (x y) : Mor (obj x) (obj y)
  shrink_self {x} (hx : 0 ≤ width x) : shrink x x = aid _
  shrink_trans {x y z} (hy : y ≤ x) (hz : z ≤ y) (w : 0 ≤ width z) :
    shrink x y ≫ₐ shrink y z = shrink x z
  crt {x y z} (h : y ⊔ z = x) (w : 0 ≤ width (y ⊓ z)) :
    (shrink x y).ker ⊓ (shrink x z).ker = ⊥
  rate : ℝ
  size {x} (wx : 0 ≤ width x) : len C (obj x) = width x * rate

section
variable (m : Mosaic A C)

private theorem iso_ker {z : El (m.obj r.big)} (k) (hk : k ≤ r.N) :
    m.shrink r.big (r.rest k) z = 0 ↔
    ∀ i : Fin r.N, k ≤ i.val → m.shrink r.big (r.strip i) z = 0 := by
  have factor (k y) (hy : y ≤ r.rest k) (wy : 0 ≤ width y) :
      m.shrink (r.rest k) y (m.shrink r.big (r.rest k) z) =
      m.shrink r.big y z := by
    rw [← m.shrink_trans (r.rest_le_big k) hy wy]
    exact (Mor.seq_apply ..).symm
  constructor
  · intro h i hi
    rw [← factor k (r.strip i) (r.node_mono (r.mono hi) (r.mono i.isLt)) (r.strip_nonneg i), h]
    simp
  · induction hk using Nat.decreasingInduction with
    | self =>
      intro _
      have hlen : len C (m.obj (r.rest r.N)) = 0 := by
        rw [m.size (r.rest_nonneg le_rfl), rest, width_node, H]
        ring
      rw [IsZeroA.eq_to (len_faithful C _ hlen)
        (m.shrink _ (r.rest r.N)), Mor.zero_apply]
    | of_succ k hk ih =>
      intro h
      let i : Fin r.N := ⟨k, hk⟩
      have lo := r.mono (Nat.le_succ k)
      have hi := r.mono hk
      have cr := m.crt (r.sup_node lo hi)
        (by rw [r.inf_node lo hi, width_node]; simp)
      apply cr.le
      exact ⟨(factor k (r.strip i) (r.node_mono le_rfl hi) (r.strip_nonneg i)).trans (h i le_rfl),
        (factor k _ (r.node_mono lo le_rfl) (r.rest_nonneg hk)).trans
          (ih (fun j hj => h j (le_trans (Nat.le_succ _) hj)))⟩

private theorem mosaic_iso :
    (bipro.lift (fun i => m.shrink r.big (r.strip i))).IsIso := by
  let f i := m.shrink r.big (r.strip i)
  have mon : (bipro.lift f).Monic := by
    refine Mor.monic_iff.mpr (fun z hz => ?_)
    have kills i : f i z = 0 := by
      rw [← bipro.lift_proj f i, Mor.seq_apply, hz]
      simp
    have hz' := (r.iso_ker m 0 (Nat.zero_le _)).mpr (fun i _ => kills i)
    have he : r.rest 0 = r.big := by simp [rest, big]
    rw [he, m.shrink_self r.big_nonneg] at hz'
    simpa using hz'
  rw [(len_faithful C).isIso_iff, (len C).rk_monic mon]
  refine ⟨rfl, ?_⟩
  rw [Length.apply_bipro]
  simp only [m.size r.big_nonneg, m.size (r.strip_nonneg _), width_big, width_strip, H, x,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end

variable {V G : Type} {W : World V A G} {v : V} {n : ℝ}

section Slab

variable {p : PlaceDiagram C A G} (basic : p.Basic W v n) {l t : ℝ} (le : l ≤ t)

private def slabMosaic (basic : p.Basic W v n) (le : l ≤ t) : Mosaic A C where
  obj x := p.slab x l t
  shrink x y := (p.shrink x y).seg l t
  shrink_self h := by rw [basic.shrink_self h]; rfl
  shrink_trans h g w := by rw [← basic.shrink_trans h g w]; rfl
  crt h w := basic.crt h w l t
  rate := (t - l) * n
  size w := by rw [(basic.slab w).len le]; ring

include basic le

theorem isIso_slab :
    (bipro.lift (fun i => (p.shrink r.big (r.strip i)).seg l t)).IsIso :=
  r.mosaic_iso (slabMosaic basic le)

theorem slab_ker {z : El (p.slab r.big l t)} (k) (hk : k ≤ r.N) :
    (p.shrink r.big (r.rest k)).seg l t z = 0 ↔
    ∀ i : Fin r.N, k ≤ i.val → (p.shrink r.big (r.strip i)).seg l t z = 0 :=
  r.iso_ker (slabMosaic basic le) k hk

end Slab

variable [Fintype V] {D : Diagram C V A G}

private def boxMosaic (valid : D.Valid W) (u : V → ℝ) : Mosaic A C where
  obj x := D.box x u
  shrink x y := D.shrink x u y u
  shrink_self h := valid.shrink_self h u
  shrink_trans h g w := valid.shrink_trans h g w le_rfl le_rfl
  crt h w := valid.crt h w u
  rate := max (W.degree u) 0
  size w := valid.len_box w u

theorem isIso_box (valid : D.Valid W) (u : V → ℝ) :
    (bipro.lift (fun i => D.shrink r.big u (r.strip i) u)).IsIso :=
  r.mosaic_iso (boxMosaic valid u)

end Rail
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
