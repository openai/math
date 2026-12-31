module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Center

/-!
# Interpreting the two supports

Over perfect rings. For equal directions we write the two steps as
the same step (automatic with the same factor and rank).
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof

open Langlands
open Langlands.AG Space chain

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} (x y : Step n E)
  {A : CommAlgCat.{0} k} [PerfectRing A p]

local notation "Paths" => pair p k [x, y] [y, x]
local notation "Host" => host p k x y

section

variable {p k x y} {d : Bool} {U V W : Lat p n A} {r : ℕ}

omit [PerfectRing k p] in
private lemma Span.tight (uv : Span d r U V) (uw : Span d r U W) (vw : Below d V W) : V = W := by
  symm
  apply (span_zero (d := d)).mp
  refine Span.mk vw ((uw.lo.scale _).trans uv.hi) ?_
  intro _ _ _ _ φ
  have := (uv.map φ).diff
  have := (uw.map φ).diff
  omega

lemma width_one {t} (hx : x.rank = 1) (hf : x.factor = y.factor) (ht : t = direct x y) :
    width x y t = 1 := by
  rw [width, ite_eq_left ht, share, ite_eq_left hf.symm, hx]

lemma center_direct {t} (hx : x.rank = 1) (hy : y.rank = 1) (hf : x.factor = y.factor)
    (ht : t = direct x y) (u : Host t A) :
    (central p k x y t).mem u ↔
      atL (input p k x y (!t)) ((root ..).app u) = atL (choice ..) u := by
  have eq : offset x y t = 0 := ite_eq_left ht
  rw [central_mem, boundary_at, eq, shrinkBy_zero]
  refine ⟨fun b => ?_, fun e => by rw [e]; exact .refl⟩
  have a := input_span (t := t) ((root p k x y t).app u) (y := y)
  rw [width_one hx hf ht, boundary_at, eq, shrinkBy_zero] at a
  exact a.tight (host_span hy _) b

lemma wing_center (a : Paths A) (t : Bool) :
    a ∈ Set.range (showWing p k x y t).app ↔
      (central p k x y t).mem ((enter ..).app a) := by
  rw [wing_range, central_mem, root_enter, choice_enter]

end

variable {p k x y}

lemma return_center (hx : x.rank = 1) (hy : y.rank = 1) (hf : x.factor = y.factor)
    (op : x.down ≠ y.down) (u : chain p k [x, y] A) :
    (central p k x y false).mem u ↔ u.src = u.tgt := by
  erw [center_direct hx hy hf (by simp [direct, op])]
  change lat.lattice (u.src y.factor) = lat.lattice (u.tgt y.factor) ↔ _
  refine ⟨fun e => funext fun i => ?_, fun h => by rw [h]⟩
  by_cases hi : i = y.factor
  · rw [hi, ← lat.pt_lattice (u.src _), e, lat.pt_lattice]
  exact (((left p k [x] [y]).app u).edge_single.inactive i (hf ▸ hi)).trans
    (((right p k [x] [y]).app u).edge_single.inactive i hi)

/-- Opposite directions, second term: return, i.e. all pairs with same
source as target (the middle vertices are independent). -/
lemma return_support (hx : x.rank = 1) (hy : y.rank = 1) (hf : x.factor = y.factor)
    (op : x.down ≠ y.down) (a : Paths A) :
    a ∈ Set.range (showWing p k x y false).app ↔
      ((pair.fst ..).app a).src = ((pair.fst ..).app a).tgt :=
  (wing_center ..).trans (return_center hx hy hf op _)

variable (hx : x.rank = 1)
include hx

local notation "EqualPaths" => pair p k [x, x] [x, x]

/-- Equal directions, first term: diagonal. -/
lemma equal_support (a : EqualPaths A) :
    a ∈ Set.range (showWing p k x x true).app ↔
      (pair.fst ..).app a = (pair.snd ..).app a := by
  let l : chain p k [x, x] ⟶ chain p k [x] := left p k [x] [x]
  rw [wing_center, center_direct hx hx rfl (by simp [direct])]
  change atL (arrival p k x) (l.app ((pair.fst ..).app a)) =
    atL (arrival p k x) (l.app ((pair.snd ..).app a)) ↔ _
  refine ⟨fun h => ?_, fun e => by rw [e]⟩
  have ends := (pair.isPullback ..).w_app a
  have c := arrival_ext (congrArg Prod.fst ends) h
  exact (chain.isPullback p k [x] [x]).app_ext c
    (step_ext (congrArg Path.tgt c) (congrArg Prod.snd ends))

lemma plane_center (u : chain p k [x, x] A) :
    (central p k x x false).mem u ↔
      Span x.down 2 (lat.lattice (u.src x.factor)) (lat.lattice (u.tgt x.factor)) := by
  erw [central_mem, boundary_at, show offset x x false = delta x.down by simp [offset, direct]]
  refine ⟨fun c => ?_, fun s => s.hi⟩
  have one (v : chain p k [x] A) :
      Span x.down 1 (lat.lattice (v.src x.factor)) (lat.lattice (v.tgt x.factor)) :=
    hx ▸ (edge_test.mp (edge_pp v)).1
  suffices ∀ U V W : Lat p n A, Span x.down 1 U V → Span x.down 1 V W →
      Below x.down (shrinkBy (delta x.down) U) W → Span x.down 2 U W from
    this _ _ _ (one ((left p k [x] [x]).app u)) (one ((right p k [x] [x]).app u)) c
  intro U V W h h' m
  refine Span.mk (h'.lo.trans h.lo) m ?_
  intro _ _ _ _ φ
  have := (h.map φ).diff
  have := (h'.map φ).diff
  omega

/-- Equal directions, second term: all pairs of flags in a common
two-dimensional subquotient killed by p. -/
lemma plane_support (a : EqualPaths A) :
    a ∈ Set.range (showWing p k x x false).app ↔
      Span x.down 2 (lat.lattice (((pair.fst ..).app a).src x.factor))
        (lat.lattice (((pair.fst ..).app a).tgt x.factor)) :=
  (wing_center ..).trans (plane_center hx _)

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
