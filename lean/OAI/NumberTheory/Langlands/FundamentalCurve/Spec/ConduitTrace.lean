module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Trace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Conduit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Framed
public import OAI.NumberTheory.Langlands.WireSys.OfCategory
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.Meter.Read
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import OAI.NumberTheory.Langlands.CocycleBasic
import OAI.NumberTheory.Langlands.TensorPP.OfCategoryInterchange
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.Meter.MulJoint

/-!
# Conduits from traces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open scoped Ac

variable {C : Ac} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]

theorem cat_rect {X Y : C} (x : Sb X) (y : Sb Y) :
    (WireSys.ofCategory C).ten.rect x y = x.tensor y :=
  TensorPP.ofCategory_rect C x y

namespace Trace

variable {E : Ac} [Tensor E] [Abel E] [Measured E] [TensorMeasured E]
  (T : Trace C E)

omit [TensorMeasured C] in
theorem point_tensor {X X' : C} {Y Y' : E}
    (p : IsoA (T.path X) Y) (q : IsoA (T.path X') Y') (x : Sb X) (y : Sb X') :
    T.point (T.tensor p q) (x.tensor y) = (T.point p x).tensor (T.point q y) := by
  change (T.tensor p q).hom.push (T.path.toAF.sub (x.tensor y)) =
    (p.hom.push _).tensor (q.hom.push _)
  rw [T.path.toSTFun.sub_tensor T.scales.exact.rightExact, ← Mor.seq_push, ← Sb.push_tensor]
  simp [tensor]
  rfl


@[instance_reducible]
def conduit : Conduit (WireSys.ofCategory C) (WireSys.ofCategory E) where
  plan X Y := IsoA (T.path X) Y
  pair := T.tensor
  cut := T.point
  ok p q i j := T.path.map i.hom ≫ₐ q.hom = p.hom ≫ₐ j.hom
  scale p := by simp [point]
  rect p q x y := by rw [cat_rect, cat_rect]; exact T.point_tensor p q x y
  map {X X' Y Y' p q i j} h x := by
    change q.hom.push (T.path.toAF.sub (i.hom.push x)) =
      j.hom.push (p.hom.push (T.path.toAF.sub x))
    rw [T.scales.exact.sub_push, ← Mor.seq_push, h, Mor.seq_push]
  refl p := by simp
  trans h k := by
    simp only [IsoA.trans_hom, AF.map_seq, Mor.seq_assoc, k]
    rw [← Mor.seq_assoc, h, Mor.seq_assoc]
  symm {X X' Y Y' p q i j} h := by
    change T.path.map i.inv ≫ₐ p.hom = q.hom ≫ₐ j.inv
    calc
      _ = T.path.map i.inv ≫ₐ (p.hom ≫ₐ j.hom) ≫ₐ j.inv := by simp
      _ = (T.path.map i.inv ≫ₐ T.path.map i.hom) ≫ₐ q.hom ≫ₐ j.inv := by rw [← h]; simp
      _ = _ := by rw [← AF.map_seq]; simp

  tensor {X X' A A' Y Y' B B' p q p' q' i j k l} h h' := by
    unfold tensor
    calc
      _ = (T.path.mul X A).inv ≫ₐ
            (T.path.map i.hom ≫ₐ p'.hom) ⊗ₐ (T.path.map k.hom ≫ₐ q'.hom) := by
        strings [T.path]
      _ = _ := by rw [h, h']; strings
  assoc p q r := by unfold tensor; strings [T.path]
  braid p q := by unfold tensor; strings [T.path]

end Trace

open ArithmeticIntersections

variable {R : Arith}

section
variable (X Y Z : R.B)

theorem gen_rect {X Y : R.B} (x : Sb (R.gen X)) (y : Sb (R.gen Y)) :
    (wires R).ten.rect (X := X) (Y := Y) x y =
      (WireSys.ofCategory R.G).ten.rect x y := by
  unfold wires TFun.wireSys
  rw [WireSys.pull_rect]
  exact (WireSys.ofCategory R.G).map_aid _

theorem gen_assoc : R.gen.iso (tAssoc X Y Z) = tAssoc (R.gen X) (R.gen Y) (R.gen Z) :=
  IsoA.ext (Arith.Bundle.map_tAssoc_hom X Y Z)

theorem gen_braid : R.gen.iso (tBraid X Y) = tBraid (R.gen X) (R.gen Y) :=
  IsoA.ext (Arith.Bundle.map_tBraid_hom X Y)

theorem gen_refl : R.gen.iso (.refl X) = .refl _ :=
  IsoA.ext (R.gen.map_aid _)

theorem gen_trans {X Y Z : R.B} (i : IsoA X Y) (j : IsoA Y Z) :
    R.gen.iso (i.trans j) = (R.gen.iso i).trans (R.gen.iso j) :=
  IsoA.ext (R.gen.map_seq ..)

theorem gen_tensor_iso {X X' Y Y' : R.B} (i : IsoA X X') (j : IsoA Y Y') :
    R.gen.iso (i.tensor j) = (R.gen.iso i).tensor (R.gen.iso j) :=
  IsoA.ext (Arith.Bundle.map_tensor X Y X' Y' i.hom j.hom)

end

namespace Conduit
variable {D : Ac} [Tensor D] {U : WireSys D}

@[instance_reducible]
def source (F : Conduit (WireSys.ofCategory R.G) U) :
    Conduit (wires R) U where
  plan X Y := F.plan (R.gen X) Y
  pair p q := F.pair p q
  cut p := F.cut p
  ok p q i j := F.ok p q (R.gen.iso i) j
  scale p := F.scale p
  rect p q x y := by rw [gen_rect]; exact F.rect p q x y
  map h := F.map h
  refl p := by rw [gen_refl]; exact F.refl p
  trans h k := by rw [gen_trans]; exact F.trans h k
  symm h := F.symm h
  tensor h k := by rw [gen_tensor_iso]; exact F.tensor h k
  assoc p q r := by rw [gen_assoc]; exact F.assoc p q r
  braid p q := by rw [gen_braid]; exact F.braid p q

@[instance_reducible]
def target (F : Conduit U (WireSys.ofCategory R.G)) :
    Conduit U (wires R) where
  plan X Y := F.plan X (R.gen Y)
  pair p q := F.pair p q
  cut p := F.cut p
  ok p q i j := F.ok p q i (R.gen.iso j)
  scale p := F.scale p
  rect p q x y := by rw [gen_rect]; exact F.rect p q x y
  map h := F.map h
  refl p := by rw [gen_refl]; exact F.refl p
  trans h k := by rw [gen_trans]; exact F.trans h k
  symm h := F.symm h
  tensor h k := by rw [gen_tensor_iso]; exact F.tensor h k
  assoc p q r := by rw [gen_assoc]; exact F.assoc p q r
  braid p q := by rw [gen_braid]; exact F.braid p q

end Conduit

variable {E : Ac.{0}} [Tensor E] [Abel E] [Measured E] [TensorMeasured E]

/-- Routing from arithmetic to a generic category along a Trace. -/
abbrev Trace.route (T : Trace R.G E) := Conduit.source (R := R) T.conduit

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec

end
end

/-!
# Frames along a conduit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Conduit

open scoped Ac

variable {C D : Ac} [Tensor C] [Tensor D]
  {S : WireSys C} {U : WireSys D} (F : Conduit S U)
  {A B P : C} {A' B' P' : D}
  (a : F.plan A A') (b : F.plan B B') (p : F.plan P P')
  {X Y G : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace G]


theorem edgeComm (x : S.Label (A ⊗ₒ P) X) (r : S.Label (P ⊗ₒ P) G) :
    EdgeComm (F.send (F.pair a p) x) (F.send (F.pair p p) r) ↔ EdgeComm x r := by
  rw [EdgeComm, ← F.send_cyl12 a p p, ← F.send_lcyl a, F.commute_iff]
  rfl

theorem send_edge24 (r : S.Label (P ⊗ₒ P) G) :
    F.send (F.pair (F.pair a p) (F.pair b p)) (edge24 r A B) =
      edge24 (F.send (F.pair p p) r) A' B' := by
  unfold edge24
  rw [F.send_iso (F.symm (F.interchange a p b p)), F.send_lcyl]

theorem send_prod {x : S.Label P X} {y : S.Label P Y} (h : x.Joint y) :
    F.send p (x.prod y) = (F.send p x).prod (F.send p y) :=
  h.push_prod _

variable [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace G]

theorem read_prod {x : S.Label P X} {y : S.Label P Y} [RankCC (S.pred P)]
    {Z : Type} [MeasurableSpace Z] {w : U.Label P' Z} {f g}
    (hf : w.Read (F.send p x) f) (hg : w.Read (F.send p y) g) :
    w.Read (F.send p (x.prod y)) (fun z => (f z, g z)) := by
  have h := ((F.commute_iff p x y).mp (hf.joint hg).commute).joint
  rw [F.send_prod p h]
  exact hf.prod hg

variable [Group G] [MeasurableMul₂ G]

omit [StandardBorelSpace G] in
private theorem iff_and {r : S.Label (P ⊗ₒ P) G} :
    S.IsCocycle P r ↔ 0 < S.mass P ∧ S.Triangle P P P r r r :=
  ⟨fun h => ⟨h.pos, h.triangle⟩, fun h => ⟨h.1, h.2⟩⟩

theorem cocycle (r : S.Label (P ⊗ₒ P) G) [RankCC (S.pred (P ⊗ₒ P ⊗ₒ P))] :
    U.IsCocycle P' (F.send (F.pair p p) r) ↔ S.IsCocycle P r := by
  rw [iff_and, iff_and, ← F.mass p]
  unfold WireSys.Triangle
  rw [← F.send_cyl12 p p p, ← F.send_lcyl p, ← F.send_cyl13 p p p]
  exact and_congr_right fun _ =>
    ⟨fun h => Meter.HasMul.of_push h (F.pos _), fun h => h.push _⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Conduit
