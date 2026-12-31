module

public import OAI.NumberTheory.Langlands.PTensor.Map
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Geometry of kernels, abstract interface

Paper 3 §§9,26. Coordinates for unary cohomology, the square space
and geometric operations, and data needed to check the geometric
trace theorem in given coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open PTensor ContinuousLinearMap

/-- Unary cohomology coordinate spaces, split in a common ambient space. -/
structure Legs (U : Type) [NormedAddCommGroup U] [NormedSpace ℂ U] where
  gr : Fin 3 → Type
  [normed : ∀ d, NormedAddCommGroup (gr d)]
  [ips : ∀ d, InnerProductSpace ℂ (gr d)]
  [complete : ∀ d, CompleteSpace (gr d)]
  i : ∀ d, gr d →L[ℂ] U
  p : ∀ d, U →L[ℂ] gr d

attribute [instance] Legs.normed Legs.ips Legs.complete

variable {U V W : Type}
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

structure Legs.Split (L : Legs U) : Prop where
  left_inv (d x) : L.p d (L.i d x) = x
  disjoint {d e} (h : d ≠ e) (x) : L.p e (L.i d x) = 0

def Legs.proj (L : Legs U) (d : Fin 3) : U →L[ℂ] U := L.i d ∘L L.p d

/-- A chart on the square cohomology. Spaces are ambient (can include
non-invariant elements in a descent problem, for instance).
`U` is for unary classes, `V` as well but with dual coefficients.
`W` is for classes on the square. -/
structure Chart (U V W : Type)
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] where
  r : Legs U
  s : Legs V
  /-- Exterior product identification. -/
  box : V ⊗π[ℂ] U ≃L[ℂ] W
  /-- Cup, evaluate coefficients and integrate. -/
  pair : U →L[ℂ] V →L[ℂ] ℂ
  /-- Restrict to diagonal and integrate. -/
  diag : W →L[ℂ] ℂ
  /-- Kernel action: cup on the left with input pulled back along first
  projection, integrate in first factor. -/
  act : W →L[ℂ] U →L[ℂ] U
  /-- Cube: convolution via pullbacks along projections to 12,23 and cup,
  integrating in middle factor. -/
  cube : W →L[ℂ] W →L[ℂ] W

namespace Chart

variable (C : Chart U V W)

/-- The pairing in complementary degrees, as a dual vector. -/
def pairing (d : Fin 3) : C.s.gr d.rev →L[ℂ] C.r.gr d →L[ℂ] ℂ :=
  C.pair.flip.bilinearComp (C.s.i d.rev) (C.r.i d)

/-- Space of kernels. -/
abbrev K := ∀ d : Fin 3, C.s.gr d.rev ⊗π[ℂ] C.r.gr d

def cross (y : V) (x : U) : W := C.box (y ⊗πₜ[ℂ] x)

def part (d : Fin 3) : C.s.gr d.rev ⊗π[ℂ] C.r.gr d →L[ℂ] W :=
  C.box.toContinuousLinearMap ∘L map (C.s.i d.rev) (C.r.i d)

/-- Exterior product, adding over degrees. -/
def includeK : C.K →L[ℂ] W :=
  ∑ d, C.part d ∘L proj d

def coords : W →L[ℂ] C.K :=
  pi fun d => map (C.s.p d.rev) (C.r.p d) ∘L C.box.symm.toContinuousLinearMap

/-- The square kernel classes. -/
def Valid (w : W) : Prop := C.includeK (C.coords w) = w

/-- Basic compatibility equations. They will suffice to check
the diagonal formula for all kernels by density of finite tensors,
and get a topological linear isomorphism. -/
structure Compatible : Prop where
  right : C.r.Split
  left : C.s.Split
  perfect (d) : Function.Bijective (C.pairing d)
  unmatched {d e : Fin 3} (h : d.rev ≠ e) (x y) :
    C.pair (C.r.i d x) (C.s.i e y) = 0
  diagonal (d : Fin 3) (y x) :
    C.diag (C.cross (C.s.i d.rev y) (C.r.i d x)) =
      (-1) ^ d.val * C.pair (C.r.i d x) (C.s.i d.rev y)
  action (y x a) : C.act (C.cross y x) a = C.pair a y • x
  composition (y x y' x') :
    C.cube (C.cross y x) (C.cross y' x') = C.pair x y' • C.cross y x'

theorem includeK_eq (t : C.K) : C.includeK t = ∑ d, C.part d (t d) := by
  simp [includeK]


theorem includeK_coords (w : W) : C.includeK (C.coords w) =
    C.box (∑ d : Fin 3, map (C.s.proj d.rev) (C.r.proj d) (C.box.symm w)) := by
  simp [includeK_eq, part, coords, Legs.proj, map_comp]

theorem part_tmul (d : Fin 3) (y x) :
    C.part d (y ⊗πₜ[ℂ] x) = C.cross (C.s.i d.rev y) (C.r.i d x) := by
  simp [part, cross]

theorem coords_cross (d : Fin 3) (y x) :
    C.coords (C.cross y x) d = (C.s.p d.rev y) ⊗πₜ[ℂ] (C.r.p d x) := by
  simp [coords, cross]

@[simp] theorem valid_zero : C.Valid 0 := by simp [Valid]

variable {C}

theorem Valid.add {w w' : W} (h : C.Valid w) (h' : C.Valid w') : C.Valid (w + w') := by
  unfold Valid at *
  rw [map_add, map_add, h, h']

theorem Valid.smul {w : W} (h : C.Valid w) (a : ℂ) : C.Valid (a • w) := by
  unfold Valid at *
  rw [map_smul, map_smul, h]

namespace Compatible

variable (h : C.Compatible)
include h

theorem coords_part (d) (t) : C.coords (C.part d t) d = t := by
  induction t using PTensor.induction_on with
  | closed => exact isClosed_eq (by fun_prop) continuous_id
  | tmul => rw [part_tmul, coords_cross, h.left.left_inv, h.right.left_inv]
  | add s t hs ht => rw [map_add, map_add, Pi.add_apply, hs, ht]

theorem coords_part_ne {d e} (hne : d ≠ e) (t) : C.coords (C.part d t) e = 0 := by
  induction t using PTensor.induction_on with
  | closed => exact isClosed_eq (by fun_prop) continuous_const
  | tmul => rw [part_tmul, coords_cross, h.right.disjoint hne, map_zero]
  | add s t hs ht => rw [map_add, map_add, Pi.add_apply, hs, ht, add_zero]

theorem coords_includeK (t : C.K) : C.coords (C.includeK t) = t := by
  funext d
  rw [includeK_eq, map_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem d (Finset.mem_univ _)
    (fun _ _ he => h.coords_part_ne he _), h.coords_part]

theorem valid_includeK (t : C.K) : C.Valid (C.includeK t) := by
  rw [Valid, h.coords_includeK]

theorem valid_part (d t) : C.Valid (C.part d t) := by
  unfold Valid
  rw [includeK_eq, Finset.sum_eq_single_of_mem d (Finset.mem_univ _), h.coords_part]
  intro e _ he
  rw [h.coords_part_ne (Ne.symm he), map_zero]

theorem valid_cross (d : Fin 3) (y x) :
    C.Valid (C.cross (C.s.i d.rev y) (C.r.i d x)) := by
  rw [← part_tmul]
  exact h.valid_part _ _

end Compatible

/-- Verify equations on valid kernels by testing pure ones. -/
theorem Valid.induction_on {P : W → Prop} {w : W} (hw : C.Valid w)
    (closed : IsClosed {w | P w})
    (cross : ∀ (d : Fin 3) y x, P (C.cross (C.s.i d.rev y) (C.r.i d x)))
    (add : ∀ a b, P a → P b → P (a+b)) : P w := by

  have h (d t) : P (C.part d t) := by
    induction t using PTensor.induction_on with
    | closed => exact closed.preimage (C.part d).continuous
    | tmul => rw [part_tmul]; exact cross _ _ _
    | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  rw [← show C.includeK (C.coords w) = w from hw, includeK_eq, Fin.sum_univ_three]
  exact add _ _ (add _ _ (h _ _) (h _ _)) (h _ _)

theorem act_cube (h : C.Compatible) (w w' : W) (a : U) :
    C.act (C.cube w w') a = C.act w' (C.act w a) := by
  obtain ⟨w, rfl⟩ := C.box.surjective w
  obtain ⟨v, rfl⟩ := C.box.surjective w'
  induction w using PTensor.induction_on with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add b c hb hc => simp [hb, hc]
  | tmul y x =>
    induction v using PTensor.induction_on with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add b c hb hc => simp [hb, hc]
    | tmul z t =>
      change C.act (C.cube (C.cross y x) (C.cross z t)) a =
        C.act (C.cross z t) (C.act (C.cross y x) a)
      rw [h.composition, map_smul, smul_apply, h.action, h.action y, map_smul, h.action,
        smul_comm]

theorem Compatible.valid_cube (h : C.Compatible) {w w' : W} (hw : C.Valid w) (hw' : C.Valid w') :
    C.Valid (C.cube w w') := by
  refine hw.induction_on (P := fun k => C.Valid (C.cube k w')) ?_ ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro d y x
    refine hw'.induction_on (P := fun k => C.Valid (C.cube _ k)) ?_ ?_ ?_
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro e z t
      rw [h.composition]
      obtain rfl | ne := eq_or_ne d e
      · exact (h.valid_cross _ _ _).smul _
      · rw [h.unmatched (by simpa using ne), zero_smul]
        exact C.valid_zero
    · intro a b ha hb
      rw [map_add]
      exact ha.add hb
  · intro a b ha hb
    rw [map_add, add_apply]
    exact ha.add hb

end Chart

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
