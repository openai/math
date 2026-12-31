module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Dark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionPart
import OAI.NumberTheory.Langlands.AFExact

/-!
# Reduction against a fresh negative line

We have some old arithmetic and a new arithmetic, line L ≤ O (unit)
in the latter; reduction is tensoring with O/L. As in det:jet, once
this annihilates old torsion we can get the exactness and length formula.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open ArithmeticIntersections Arith
open scoped Ac
variable {S R : Arith} (u : R.UnitForm)

abbrev reduce : AF R.C R.C := tLeft (R.unit.shadow u).quot

def red : AT (AF.id _) (reduce u) where
  app X := (tLUnit X).inv ≫ₐ (R.unit.shadow u).proj ▷ₐ X
  natural {X Y} f := by
    apply (tLUnit X).hom_epic.cancel.mp
    change (tLUnit X).hom ≫ₐ f ≫ₐ _ =
      _ ≫ₐ _ ≫ₐ (R.unit.shadow u).quot ◁ₐ f
    erw [← Mor.seq_assoc, ← tLUnit_nat, Mor.seq_assoc,
      IsoA.hom_inv_seq, Mor.seq_assoc, IsoA.hom_inv_seq, wl_seq_wr, wr_seq_wl]

theorem red_epic (X) : ((red u).app X).Epic :=
  (tLUnit _).inv_epic.seq ((tRight_rightExact _).map_epic (Sb.proj_epic _))

theorem red_ker (X) : ((red u).app X).ker = u.eclipse (⊤ : Sb X) := by
  rw [red, Mor.ker_seq, Form.eclipse, Sb.tensor_top, (tRight_rightExact X).sub_eq_ker_proj,
    IsoA.push_eq_pull]
  rfl

abbrev foil (F : Map S R) (u : R.UnitForm) := F.c.seq (reduce u)

structure Clean (F : Map S R) (u : R.UnitForm) (m : ℝ) : Prop where
  nonpos : u ≤ 0
  depth : u.deg = -m
  dry (X : S.C) [IsTorsion X] : IsZeroA (foil F u X)

namespace Clean
variable {u} {F : Map S R} {m : ℝ} (h : Clean F u m)
include h

lemma tors : IsTorsion (R.unit.shadow u).quot :=
  (R.unit.fiber_eq_top _).mp (R.unit.fiber_shadow h.nonpos)

lemma torsion (Y) : IsTorsion (reduce u Y) := by
  have := h.tors
  change IsTorsion (_ ⊗ₒ Y)
  infer_instance

lemma bundle (X) [IsBundle X] :
    R.deg (reduce u X) = m * R.rk X := by
  have e := R.deg_exact (R.unit.shadow u).short
  have z : R.deg R.unit.obj = 0 := R.deg_unit
  rw [z, R.unit.deg_shadow h.nonpos, h.depth] at e
  have w : R.deg (R.unit.shadow u).quot = m := by linarith
  have := h.tors
  change R.deg (_ ⊗ₒ X) = _
  rw [R.deg_tensor_right, IsTorsion.rk_eq, w, zero_mul, zero_add]

omit h in
private lemma right : (foil F u).RightExact :=
  F.exactC.rightExact.seq (R.rightExact_left _)

lemma degree (X) : R.deg (foil F u X) = m * S.rk X := by
  obtain ⟨e,p⟩ := (right (F := F) (u := u)) (S.tors X).short.exact (Sb.proj_epic _)
  have i := Mor.isIso_iff.mpr ⟨e.monic_iff.mpr ((h.dry _).eq_from _), p⟩
  have y (Z) : R.rk (F.c Z) = S.rk Z :=
    (R.rank_iso (F.fiber.app Z)).trans (F.rank_eq _)
  rw [R.deg_iso i.iso, S.rk_exact (S.tors X).short, IsTorsion.rk_eq, zero_add]
  change R.deg (reduce u (F.c (S.tors X).quot)) = _
  rw [h.bundle, y]

lemma exact : (foil F u).Exact := by
  intro X Y Z f g s
  let D := foil F u
  have hg := (right (F := F) (u := u)) s.exact s.epic
  refine ⟨?_, hg.1, hg.2⟩
  have : IsTorsion (D X) := h.torsion _
  have e := R.deg_exact (D.map f).short_factor
  have a := R.deg_exact (D.map g).short_factor
  rw [hg.2.range, R.deg_top, ← hg.1.range] at a
  rw [h.degree, h.degree, S.rk_exact s] at a
  rw [h.degree] at e
  rw [Mor.monic_iff_ker, ← (D.map f).ker.range_incl]
  have z : IsZeroA (D.map f).ker.obj := by
    by_contra ne
    have t := R.deg_pos ne
    linarith
  rw [z.eq_from (D.map f).ker.incl, Mor.range_zero]

end Clean

/-- Functor carries the negative ideals acting on objects. -/
def MapsIdeal (u : R.UnitForm) (v : S.UnitForm) (g : AF R.C S.C) : Prop :=
  ∀ X, g.sub (u.eclipse (⊤ : Sb X)) = v.eclipse ⊤

theorem MapsIdeal.compare {u : R.UnitForm} {v : S.UnitForm} {g : AF R.C S.C}
    (h : MapsIdeal u v g) (e : g.Exact) :
    ∃ b : AI ((reduce u).seq g) (g.seq (reduce v)),
      ∀ X, g.map ((red u).app X) ≫ₐ (b.app X).hom = (red v).app (g X) := by
  have k (X) : (g.map ((red u).app X)).ker = ((red v).app (g X)).ker := by
    rw [← e.sub_ker, red_ker, h, red_ker]
  let b X := (e.map_epic (red_epic _ _)).iso (red_epic _ _) (k X)
  have p X : g.map ((red u).app X) ≫ₐ (b X).hom = _ := Mor.Epic.iso_hom ..
  refine ⟨⟨b,?_⟩,p⟩
  intro X Y f
  apply (e.map_epic (red_epic u X)).cancel.mp
  rw [AF.seq_map, ← Mor.seq_assoc, ← g.map_seq, ← AT.natural,
    g.map_seq, Mor.seq_assoc, p, ← Mor.seq_assoc _ (b X).hom, p]
  exact (red v).natural _

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
