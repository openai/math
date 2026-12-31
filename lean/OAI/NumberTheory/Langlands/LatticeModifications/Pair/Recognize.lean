module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Screen.Sees
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.Axis
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Rows
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Screen.Model.Mismatch
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Outgoing
import OAI.CategoryTheory.Langlands.ExactChainBasic
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Positive recognition at projective grids

P4 `pair:recognition`. We first recognize on the finite projection.
Rather than making an image factorization there, we just make the two
terms of the proposed cut of the cone. Vanishing above cohomological
index -1 propagates from the left box for the projected high term. So
degree-zero evaluations of the projected low term are the pointwise
cokernels. If they pass tests we can propagate concentration in degree
zero; thus we have the strong phase bounds and can compare cuts.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open _root_.CategoryTheory Limits

variable {s : Format} {C : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]
  {P : Price C} {R : Screen s C E} {X U V H L : C}

namespace Screen.Model

variable (m : R.Model P)
include m

private theorem laces (X : C) : (R.rows X).Laced where
  lace t := m.laced t (tower X)
  span {l _} h j hz := by
    have st := m.span (C.pack ((tower X).obj j)) h
    rw [List.sum_eq_zero] at st
    · exact len_faithful _ _ (le_antisymm st ((len E).nonneg _))
    · intro x hx
      obtain ⟨_,hi,rfl⟩ := List.mem_map.mp hx
      exact (len E).isZero (hz _ hi)


theorem tests (hp : R.Pos X) : R.Tests X :=
  (laces m X).exact (fun _ _ hk => by rw [rows_value]; exact pos_iff_zero.mp hp _ _ hk)

theorem aligned (ok : s.Ok)
    (t : C.ext U X V) (hu : Above (R.view s.box) 1 U) (hv : Below (R.view s.box) 0 V)
    (hx : R.Ready X) :
    R.Up 1 U ∧ R.Pos V := by
  have co : R.Cohom := m.cohom
  have high : R.Up 1 U := by
    intro i j hj
    rw [← rows_value]
    apply (laces m U).high ok 0 _ i j (by omega)
    intro k hk
    rw [rows_value]
    exact hu k (by exact_mod_cast (by omega : -k < 1))
  have up := co.cone_up (n := 0) t (fun i j hj => high i j (by omega)) hx.1
  obtain ⟨_,_,t⟩ := t
  have ex := (co.tests t high).mp hx.2
  refine ⟨high, pos_iff_zero.mpr ?_⟩
  intro i j hj
  rw [← rows_value]
  exact (laces m V).concentrate ok (by
    intro k hk
    rw [rows_value]
    rcases hk.lt_or_gt with h | h
    · exact hv k (by exact_mod_cast neg_pos.mpr h)
    · exact up _ k (by omega)) ex i j hj


theorem judge (ok : s.Ok) (t : C.ext H X L)
    (hh : P.High (3/100) H) (hl : P.Low (97/100) L) (hx : R.Ready X) :
    R.Up 1 H ∧ R.Pos L := by
  obtain ⟨U,V,c,hu,hv⟩ := m.box_trunc X 1
  norm_num at hu hv
  obtain ⟨uh,vp⟩ := m.aligned ok c hu hv hx
  obtain ⟨W,a,b,w⟩ := m.mismatch ok c hu hv t hh hl
  rw [debt_zero vp] at w
  have z := P.mass_eq_zero_iff.mp (le_antisymm w (P.mass_nonneg _))
  exact ⟨fun _ _ hj => (uh _ _ hj).of_iso
    (obsIso _ (a.iso₁ z).some.symm _), vp.of_iso (b.iso₂ z).some⟩

end Screen.Model

namespace Projector

open CategoryTheory.Langlands

variable (F : Projector R)
omit [Measured E]

omit [Abel E] in
theorem up (n : ℤ) (X : C) :
    R.Up n X ↔ F.screen.Up n (F.proj.obj X) :=
  ⟨fun h i j hj => (h i j hj).of_iso (F.obsCompare _ _ _).symm,
    fun h i j hj => (h i j hj).of_iso (F.obsCompare _ _ _)⟩

omit [Abel E] in
theorem pos (X : C) :
    R.Pos X ↔ F.screen.Pos (F.proj.obj X) := by
  rw [Screen.pos_iff_zero, Screen.pos_iff_zero]
  exact ⟨fun h i j hj => (h i j hj).of_iso (F.obsCompare _ _ _).symm,
    fun h i j hj => (h i j hj).of_iso (F.obsCompare _ _ _)⟩

theorem tests (X : C) :
    R.Tests X ↔ F.screen.Tests (F.proj.obj X) :=
  forall_congr' (fun _ => ExactChain.iso_iff (fun _ => (F.compare _).app _) (fun _ => F.edge ..))

end Projector

namespace Screen.Projects

variable (h : R.Projects P)
include h


/-- Left box reflection with arbitrary tails. -/
theorem cost_total (X : C) :
    P.mass X ≤ (1/250) * total (R.view s.box) X := by
  obtain ⟨F,w⟩ := h.exists_sound
  have eq : total (R.view s.box) X =
      total (F.screen.view s.box) (F.proj.obj X) :=
    congrArg (fun f : ℤ → ℝ => ∑ᶠ j, f j) (funext fun j => (len E).iso (F.obsCompare s.box X j))
  rw [eq]
  linarith [w.model.box.cost (F.proj.obj X), w.mass' X]

theorem cost_pos (hp : R.Pos X) :
    P.mass X ≤ (1/250) * len E (R.view s.box (C.pack X)) := by
  have w := h.cost_total X
  rw [total, finsum_eq_single _ (0 : ℤ), obs_zero] at w
  · exact w
  · intro j hj
    exact (len E).isZero (pos_iff_zero.mp hp _ j hj)

theorem align {a : ℝ} (ha : a ∈ Set.Icc (5/100) (95/100))
    (hx : R.Ready X) :
    R.Up 1 (P.upper a X) ∧ R.Pos (P.lower a X) := by
  obtain ⟨F,w⟩ := h.exists_sound
  rw [F.up, F.pos]
  exact w.model.judge h.ok ((P.cut a X).ext.map F.exact)
    (w.above (P.high_ge (P.upper_high a X)) (by linarith [ha.1]))
    (F.price.low_mono (w.below (P.lower_low a X)) (by linarith [ha.2]))
    ⟨(F.up _ _).mp hx.1, (F.tests _).mp hx.2⟩

theorem sees : R.Sees where
  cohom := h.cohom
  tests hp := by
    obtain ⟨F,w⟩ := h.exists_sound
    exact (F.tests _).mpr (w.model.tests ((F.pos _).mp hp))
  detect {X} hx := by
    have z := hx s.box 0
    rw [obs_zero] at z
    have w := h.cost_pos hx.pos
    change _ ≤ _ * len E ((R.view s.box).sample X) at w
    rw [(len E).isZero z, mul_zero] at w
    exact P.mass_eq_zero_iff.mp (le_antisymm w (P.mass_nonneg _))
  splits hx := ⟨_, _, (P.cut (1/2) _).ext, h.align (by constructor <;> norm_num) hx⟩

theorem good : R.grid.Good := h.sees.good

theorem phases (hp : R.Pos X) :
    P.Ioc (-5/100) (5/100) X := by
  have ha := h.align (a := 5/100) (by constructor <;> norm_num) (h.sees.ready hp)
  have hb := h.align (a := -5/100 + 1) (by constructor <;> norm_num) hp.ready_shift
  have za := (h.sees.tight (P.cut ..).ext ha.1 ha.2).1 hp.down
  have zb := (h.sees.tight (P.cut ..).ext hb.1 hb.2).2 (hp.up.shift 1)
  exact ⟨(P.cut ..).high_iff.mpr ((P.lower_susp (C.shift_one _) _).isZero_iff.mp zb),
    (P.cut ..).low_iff.mpr za⟩


theorem late (X : C.ac) (t : s.Test) (k : ℕ) (hk : s.last t < k) :
    IsZeroA (R.view (s.atTerm t k) X) := by
  obtain ⟨F,w⟩ := h.exists_sound
  let Y := F.proj.obj (C.unpack X)
  obtain ⟨L, _, ht⟩ := (Model.laces w.model Y).lace t
  have z : IsZeroA ((F.screen.rows Y).value (s.atTerm t k) 0) :=
    (L.f_epic k 0 (ht (k+1) (by omega) _)).cancel.mp
      (((ht k hk _).eq_from _).trans ((ht k hk _).eq_from _).symm)
  exact z.of_iso ((F.compare _).app X)

theorem short : R.grid.Short :=
  fun t => ⟨s.last t + 1, fun k hk X => h.late X t k hk⟩

end Screen.Projects
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
