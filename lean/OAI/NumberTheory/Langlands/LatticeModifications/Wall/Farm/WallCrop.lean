module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Param
public import OAI.NumberTheory.Langlands.AG.WeakCone
public import OAI.NumberTheory.Langlands.AG.Rows

/-!
# Masses on a vertical model

Row masses form a symmetric multilinear function of line classes
on the special fibre. We formulate their positivity with a locality:
even localized cone nonnegativity along the closure of a row suffices.

The integration-by-parts identity uses evaluations in units in which
the parameter has value 1; no matter how the parameter is realized.
Normalization of masses (e.g. factorial conventions, ambient plaque
factor) is not prescribed by this API.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm

open _root_.CategoryTheory AG

variable {R : Roster} {S : Shape R} {O : Layer S}

structure Crop (M : Farm O) where
  dim : ℕ
  ι : Type
  [ft : Fintype ι]
  row : ι → M.param.Touch
  mass : List (EPicR M.special.gd) → ι → ℝ

attribute [instance] Crop.ft

/-- Weak along all specializations of the center. -/
def Mild {M : Farm O} (t : M.param.Touch) (L : EPicR M.special.gd) : Prop :=
  ∀ x, t.center ⤳ Space.ptMap M.spIncl x → L ∈ M.special.gd.weakAt x

lemma mild_of_weak {M : Farm O} {L : EPicR M.special.gd} (h : L ∈ M.special.gd.weak)
    (t : M.param.Touch) : Mild t L :=
  fun x _ => GD.mem_weak_iff.mp h x

namespace Crop

variable {M : Farm O} (C : Crop M)

/-- Honest charges. -/
structure Honest : Prop where
  vanishes {ls} : ls.length ≠ C.dim → ∀ i, C.mass ls i = 0
  cup_perm {ls ls'} : ls.Perm ls' → ∀ i, C.mass ls i = C.mass ls' i
  cup_add (u v ls i) : C.mass ((u+v)::ls) i = C.mass (u::ls) i + C.mass (v::ls) i
  cup_smul (r : ℝ) (u ls i) : C.mass ((r • u)::ls) i = r * C.mass (u::ls) i
  ibp (d e ls) :
    ∑ i, (C.row i).eval d * C.mass (M.cl e :: ls) i =
      ∑ i, (C.row i).eval e * C.mass (M.cl d :: ls) i
  local_pos {ls i} : (∀ L ∈ ls, Mild (C.row i) L) → 0 ≤ C.mass ls i
  locality {L i} : Mild (C.row i) L → Mild (C.row i) (-L) → ∀ ls, C.mass (L::ls) i = 0

/-- Pure power. -/
def load (L : EPicR M.special.gd) (i : C.ι) : ℝ := C.mass (List.replicate C.dim L) i

def gross (L : EPicR M.special.gd) : ℝ := ∑ i, C.load L i

def yield (ls : List (EPicR M.special.gd)) : ℝ := ∑ i, C.mass ls i

namespace Honest

variable {C} (h : C.Honest)
include h

lemma positive {ls} (hl : ∀ L ∈ ls, L ∈ M.special.gd.weak) (i) : 0 ≤ C.mass ls i :=
  h.local_pos fun L hm => mild_of_weak (hl L hm) _

lemma zero (ls i) : C.mass (0::ls) i = 0 := by simpa using h.cup_smul 0 0 ls i

lemma neg (u ls i) : C.mass ((-u)::ls) i = - C.mass (u::ls) i := by
  simpa using h.cup_smul (-1) u ls i

lemma yield_perm {ls ls'} (e : ls.Perm ls') : C.yield ls = C.yield ls' :=
  Finset.sum_congr rfl fun i _ => h.cup_perm e i

lemma yield_add (u v ls) :
    C.yield ((u + v)::ls) = C.yield (u::ls) + C.yield (v::ls) := by
  simp [yield, h.cup_add, Finset.sum_add_distrib]

lemma yield_cl (d ls) : C.yield (M.cl d :: ls) = 0 := by
  simpa [yield, h.zero] using h.ibp (VDivR.scalar M.param) d ls

lemma yield_add_cl (u d ls) : C.yield ((u + M.cl d)::ls) = C.yield (u::ls) := by
  rw [h.yield_add, h.yield_cl, add_zero]

lemma yield_congr {ls ls'} (hls : List.Forall₂ (fun x y => ∃ d, x = y + M.cl d) ls ls') :
    C.yield ls = C.yield ls' := by
  suffices ∀ t, C.yield (ls ++ t) = C.yield (ls' ++ t) from by simpa using this []
  induction hls with
  | nil => exact fun _ => rfl
  | @cons x y xs ys e _ ih =>
    obtain ⟨d,rfl⟩ := e
    intro t
    rw [List.cons_append,List.cons_append,h.yield_add_cl]
    rw [← h.yield_perm List.perm_middle, ← h.yield_perm (List.perm_middle (l₁ := ys))]
    exact ih _

lemma gross_add_cl (u d) : C.gross (u + M.cl d) = C.gross u := by
  refine h.yield_congr ?_
  generalize C.dim = n
  induction n with
  | zero => exact .nil
  | succ n ih => rw [List.replicate_succ, List.replicate_succ]; exact .cons ⟨_,rfl⟩ ih

lemma mass_congr {ls ls'} {i} (hls : List.Forall₂ (fun x y =>
      Mild (C.row i) (x-y) ∧ Mild (C.row i) (y-x)) ls ls') :
    C.mass ls i = C.mass ls' i := by
  suffices ∀ t, C.mass (ls ++ t) i = C.mass (ls' ++ t) i from by simpa using this []
  induction hls with
  | nil => exact fun _ => rfl
  | @cons x y xs ys e _ ih =>
    intro t
    have hg : C.mass (x::(xs++t)) i = C.mass (y::(xs++t)) i := by
      have := h.locality e.1 (by rw [neg_sub]; exact e.2) (xs++t)
      rw [sub_eq_add_neg, h.cup_add, h.neg, ← sub_eq_add_neg, sub_eq_zero] at this
      exact this
    rw [List.cons_append,List.cons_append,hg]
    rw [← h.cup_perm List.perm_middle, ← h.cup_perm (List.perm_middle (l₁ := ys))]
    exact ih _

lemma load_congr {u v i} (h₁ : Mild (C.row i) (u-v)) (h₂ : Mild (C.row i) (v-u)) :
    C.load u i = C.load v i := by
  apply h.mass_congr
  generalize C.dim = n
  induction n with
  | zero => exact .nil
  | succ n ih => rw [List.replicate_succ, List.replicate_succ]; exact .cons ⟨h₁,h₂⟩ ih

lemma load_nonneg {u i} (hu : Mild (C.row i) u) : 0 ≤ C.load u i := by
  apply h.local_pos
  simp [List.mem_replicate,hu]

lemma gross_nonneg {u} (hu : u ∈ M.special.gd.weak) : 0 ≤ C.gross u :=
  Finset.sum_nonneg fun _ _ => h.load_nonneg (mild_of_weak hu _)

end Honest

/-- Change normalization of all charges by a scalar. -/
def scale (s : ℝ) : Crop M :=
  { C with mass := fun ls i => s * C.mass ls i }

lemma scale_mass (s ls i) : (C.scale s).mass ls i = s * C.mass ls i := rfl
lemma scale_load (s L i) : (C.scale s).load L i = s * C.load L i := rfl

lemma scale_gross (s L) : (C.scale s).gross L = s * C.gross L := by
  rw [gross, gross, Finset.mul_sum]; rfl

lemma Honest.scale {C : Crop M} (h : C.Honest) {s : ℝ} (hs : 0 ≤ s) : (C.scale s).Honest where
  vanishes he i := by erw [scale_mass,h.vanishes he,mul_zero]
  cup_perm hp i := by erw [scale_mass,scale_mass,h.cup_perm hp]
  cup_add _ _ _ _ := by erw [scale_mass,scale_mass,scale_mass,h.cup_add,mul_add]
  cup_smul _ _ _ _ := by erw [scale_mass,scale_mass,h.cup_smul,mul_left_comm]
  ibp d e ls := by
    have aux (d e ls) :
        ∑ i, ((C.scale s).row i).eval d * (C.scale s).mass (M.cl e :: ls) i =
        s * ∑ i, (C.row i).eval d * C.mass (M.cl e :: ls) i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
    rw [aux,aux,h.ibp]
  local_pos e := mul_nonneg hs (h.local_pos e)
  locality e f _ := by rw [scale_mass, h.locality e f, mul_zero]

end Crop
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
