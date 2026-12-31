module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LWire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArrowBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Horizontal realization on wires
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

private theorem rank_sb (m : Map R S) {X} (p : Sb X) :
    (len _).sb (m.g.sub p) = (len _).sb p :=
  ((len _).iso (m.exactG.leftExact.objComp_isIso p).iso.symm).trans (m.rank_eq p.obj)

private theorem faithfulG (m : Map R S) : m.g.Faithful := by
  rw [m.exactG.faithful_iff]
  intro X h
  rw [← (len_faithful _).eq_zero] at *
  exact (m.rank_eq X).symm.trans h

theorem BasedMap.rank_arrow {C : Ac} [Tensor C]
    {F : TFun C R.B} {G : TFun C S.B} (m : BasedMap F G) {X Y}
    (f : Mor (F.bundle X).gen (F.bundle Y).gen) :
    (len _).rk (m.arrow f) = (len _).rk f := by
  rw [BasedAddMap.arrow, (len _).rk_epic_seq (IsoA.inv_epic _),
    (len _).rk_seq_monic _ (IsoA.hom_monic _)]
  rw [Length.rk, ← m.exactG.sub_range]
  exact rank_sb m.toMap _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable (L : T.Level) {X Y Z : B.R.NG}

theorem liftArrow_seq (f : Mor (L.wire X).gen (L.wire Y).gen)
    (g : Mor (L.wire Y).gen (L.wire Z).gen) :
    L.liftArrow (f ≫ₐ g) = L.liftArrow f ≫ₐ L.liftArrow g :=
  (L.horiz false).realize.arrow_seq ..

theorem liftArrow_sub (f g : Mor (L.wire X).gen (L.wire Y).gen) :
    L.liftArrow (f - g) = L.liftArrow f - L.liftArrow g :=
  (L.horiz false).realize.arrow_sub ..

theorem liftArrow_rank (f : Mor (L.wire X).gen (L.wire Y).gen) :
    (len _).rk (B.R.ng.map (L.liftArrow f)) = (len _).rk f :=
  (L.horiz false).realize.rank_arrow f

theorem liftArrow_injective : Function.Injective (L.liftArrow (X := X) (Y := Y)) :=
  (L.horiz false).realize.arrow_injective (faithfulG (L.horiz false).realize.toMap)

theorem down_liftArrow (f : Mor (L.wire X).gen (L.wire Y).gen) :
    L.downArrow (L.liftArrow f) = f := by
  have h : ∃ g, L.liftArrow g = L.liftArrow f := ⟨_, rfl⟩
  rw [downArrow, dite_eq_left h]
  exact L.liftArrow_injective h.choose_spec

theorem wireRat_liftArrow (f : Mor (L.wire X).gen (L.wire Y).gen) :
    L.WireRat (L.liftArrow f) ↔ (L.wire X).Rat (L.wire Y) f := by
  refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
  rintro ⟨g, h, e⟩
  rwa [← L.liftArrow_injective e]

variable {L}

theorem WireRat.lift_down {f : Mor X Y} (h : L.WireRat f) :
    L.liftArrow (L.downArrow f) = f := by
  obtain ⟨g, -, rfl⟩ := h
  rw [down_liftArrow]

theorem WireRat.down {f : Mor X Y} (h : L.WireRat f) :
    (L.wire X).Rat (L.wire Y) (L.downArrow f) :=
  (L.wireRat_liftArrow _).mp (by rwa [h.lift_down])

private theorem ambient_genGraph (f : Mor X Y) :
    B.R.nInclT.genGraph (C := B.R.N) (X := X) (Y := Y) (B.R.ng.map f) =
      (B.R.ng.map f).graph := by
  ext v
  erw [AF.genGraph, AF.mem_graphSb, Mor.mem_graph]
  let a := (B.R.ofNG X).bip (B.R.ofNG Y)
  change (B.R.ng.map f).act ((a.map _ bip.fst).act v) =
    (a.map _ bip.snd).act v ↔ _
  rw [Bundle.map_fst, Bundle.map_snd]

variable (L)

theorem liftCut_genGraph (f : Mor (L.wire X).gen (L.wire Y).gen) :
    L.liftCut (X := bip X Y) ((L.horiz false).F.genGraph f) =
      (B.R.ng.map (L.liftArrow f)).graph :=
  ((L.horiz false).realize.cut_genGraph f).trans (ambient_genGraph (L.liftArrow f))

section
variable [ResolutionAPI false]

private theorem valid : (L.horiz false).Valid false :=
  L.D.sub.horiz_valid false (by simp)

theorem mem_range_liftCut_iff (p : (B.R.ofNG X).Cut) :
    p ∈ Set.range L.liftCut ↔ L.D.sub.mem (X := X) p := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨q, rfl⟩ := (valid L).full u
    unfold liftCut
    erw [(valid L).realize_cut]
    exact q.property
  · intro h
    exact ⟨_, (valid L).realize_cut (X := X) ⟨p, h⟩⟩

theorem mem_range_liftArrow_iff (f : Mor X Y) :
    f ∈ Set.range L.liftArrow ↔ L.D.sub.mem (X := bip X Y) (B.R.ng.map f).graph := by
  erw [← mem_range_liftCut_iff, ← ambient_genGraph]
  exact (L.horiz false).realize.mem_range_arrow_iff
    (faithfulG (L.horiz false).realize.toMap) (B.R.ng.map f)

theorem rat_liftArrow_iff (f : Mor (L.wire X).gen (L.wire Y).gen) :
    (B.R.ofNG X).Rat (B.R.ofNG Y) (B.R.ng.map (L.liftArrow f)) ↔
      (L.wire X).Rat (L.wire Y) f :=
  (L.horiz false).realize.rat_arrow_iff (valid L).cutExact f

theorem wireRat_iff (f : Mor X Y) :
    L.WireRat f ↔ (B.R.ofNG X).Rat (B.R.ofNG Y) (B.R.ng.map f) ∧
      L.D.sub.mem (X := bip X Y) (B.R.ng.map f).graph := by
  rw [← mem_range_liftArrow_iff]
  constructor
  · rintro ⟨g, h, rfl⟩
    exact ⟨(L.rat_liftArrow_iff g).mpr h, _, rfl⟩
  · rintro ⟨h, g, rfl⟩
    exact ⟨g, (L.rat_liftArrow_iff g).mp h, rfl⟩

end

theorem liftArrow_map {U V : B.R.N} (i : Mor U V) :
    L.liftArrow (X := U) (Y := V) (L.H.gen.map ((L.horiz false).F.map i)) =
      B.R.nWeak.map i :=
  (L.horiz false).realize.arrow_map i

set_option backward.isDefEq.respectTransparency.types false in
theorem liftArrow_aid (X : B.R.NG) :
    L.liftArrow (aid (L.wire X).gen) = aid X := by
  have h := L.liftArrow_map (aid (show B.R.N from X))
  rw [AF.map_aid, AF.map_aid, AF.map_aid] at h
  exact h

theorem integral_liftArrow_iff (f : Mor (L.wire X).gen (L.wire Y).gen) :
    (B.R.ofNG X).Integral (B.R.ofNG Y) (B.R.ng.map (L.liftArrow f)) ↔
      (L.wire X).Integral (L.wire Y) f := by
  constructor
  · rintro ⟨i, h⟩
    refine ⟨L.H.obj.map ((L.horiz false).F.map (X := X) (Y := Y) i), L.liftArrow_injective ?_⟩
    exact (L.liftArrow_map (U := X) (V := Y) i).trans h
  · exact (L.horiz false).realize.integral_arrow f

theorem wireRat_of_integral (f : Mor X Y)
    (h : (B.R.ofNG X).Integral (B.R.ofNG Y) (B.R.ng.map f)) :
    L.WireRat f := by
  obtain ⟨i, h⟩ := h
  exact ⟨_, Bundle.rat_map _ _ (L.H.obj.map ((L.horiz false).F.map (X := X) (Y := Y) i)),
    (L.liftArrow_map (U := X) (V := Y) i).trans h⟩

theorem wire_neutral (X : B.R.NG) : (L.wire X).Neutral := by
  let m := (L.horiz false).realize
  have t : NeutralObj (m.c (L.wire X).obj) :=
    (B.R.neutral_ofNG X).obj.of_iso (m.ciso X)
  exact Bundle.neutral_iff.mpr
    ⟨(m.deg_eq _).symm.trans t.deg, fun U => by
      erw [← m.deg_eq U.obj,
        B.R.deg_iso (m.exactC.leftExact.objComp_isIso U).iso]
      exact t.nonpos _⟩

theorem liftArrow_zero : L.liftArrow (X := X) (Y := Y) 0 = 0 := by
  simpa using L.liftArrow_sub (X := X) (Y := Y) 0 0

theorem liftArrow_neg (f : Mor (L.wire X).gen (L.wire Y).gen) :
    L.liftArrow (-f) = -L.liftArrow f := by
  simpa [liftArrow_zero] using L.liftArrow_sub 0 f

theorem liftArrow_add (f g : Mor (L.wire X).gen (L.wire Y).gen) :
    L.liftArrow (f + g) = L.liftArrow f + L.liftArrow g := by
  simpa [liftArrow_neg] using L.liftArrow_sub f (-g)
