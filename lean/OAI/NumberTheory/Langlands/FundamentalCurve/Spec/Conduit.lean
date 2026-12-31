module

public import OAI.NumberTheory.Langlands.WireLabel
public import OAI.NumberTheory.Langlands.ShapeBatch
public import OAI.NumberTheory.Langlands.Meter.Law
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Moving between wire systems

An interface useful for carrying labels along tensor constructions without
fixing the destination wire in advance. Think: embedding along a tensor functor,
followed by arbitrary isomorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open scoped Ac

variable {C D : Ac} [Tensor C] [Tensor D]

structure Conduit (S : WireSys C) (U : WireSys D) where
  /-- Plans for transfer. -/
  plan (X : C) (Y : D) : Type
  pair : ∀ {X X' Y Y'}, plan X Y → plan X' Y' → plan (X ⊗ₒ X') (Y ⊗ₒ Y')
  cut : ∀ {X Y}, plan X Y → RankHom (S.pred X) (U.pred Y)
  /-- Pairs of compatible isomorphisms. -/
  ok : ∀ {X X' Y Y'}, plan X Y → plan X' Y' → IsoA X X' → IsoA Y Y' → Prop
  scale {X Y} (p : plan X Y) : (cut p).scale = 1
  rect {X X' Y Y'} (p : plan X Y) (q : plan X' Y') (x x') :
    cut (pair p q) (S.ten.rect x x') = U.ten.rect (cut p x) (cut q x')
  map {X X' Y Y'} {p : plan X Y} {q : plan X' Y'} {i j} :
    ok p q i j → ∀ x, cut q (S.map i.hom x) = U.map j.hom (cut p x)
  refl {X Y} (p : plan X Y) : ok p p (.refl X) (.refl Y)

  trans {X X' X'' Y Y' Y''} {p : plan X Y} {q : plan X' Y'} {r : plan X'' Y''} {i j k l} :
    ok p q i j → ok q r k l → ok p r (i.trans k) (j.trans l)
  symm {X X' Y Y'} {p : plan X Y} {q : plan X' Y'} {i j} :
    ok p q i j → ok q p i.symm j.symm
  tensor {X X' A A' Y Y' B B'} {p : plan X Y} {q : plan A B}
      {p' : plan X' Y'} {q' : plan A' B'} {i j k l} :
    ok p p' i j → ok q q' k l → ok (pair p q) (pair p' q') (i.tensor k) (j.tensor l)
  assoc {X X' X'' Y Y' Y''} (p : plan X Y) (q : plan X' Y') (r : plan X'' Y'') :
    ok (pair (pair p q) r) (pair p (pair q r)) (tAssoc ..) (tAssoc ..)
  braid {X X' Y Y'} (p : plan X Y) (q : plan X' Y') :
    ok (pair p q) (pair q p) (tBraid ..) (tBraid ..)

namespace Conduit

variable {S : WireSys C} {U : WireSys D} (F : Conduit S U)
  {X X' X'' : C} {Y Y' Y'' : D}
  (p : F.plan X Y) (q : F.plan X' Y') (r : F.plan X'' Y'')

@[simp] theorem rk_cut (x) : rk (F.cut p x) = rk x := by
  rw [RankHom.rk_apply, F.scale, one_mul]

include p in
theorem mass : S.mass X = U.mass Y := by
  simpa using (F.rk_cut p ⊤).symm


theorem pos : 0 < (F.cut p).scale := by rw [F.scale]; norm_num

theorem injective : Function.Injective (F.cut p) := (F.cut p).injective (F.pos p)

theorem interchange {X₄ : C} {Y₄ : D} (s : F.plan X₄ Y₄) :
    F.ok (F.pair (F.pair p q) (F.pair r s)) (F.pair (F.pair p r) (F.pair q s))
      (tInterchange ..) (tInterchange ..) :=
  F.trans (F.assoc ..) <|
    F.trans (F.tensor (F.refl p)
     (F.trans (F.symm (F.assoc q r s)) <|
       F.trans (F.tensor (F.braid q r) (F.refl s)) (F.assoc r q s))) (F.symm (F.assoc ..))

theorem cyl (x) :
    F.cut (F.pair p q) (S.ten.cyl _ x) = U.ten.cyl _ (F.cut p x) := by
  simpa using F.rect p q x ⊤

theorem lcyl (x) :
    F.cut (F.pair p q) (S.ten.lcyl _ x) = U.ten.lcyl _ (F.cut q x) := by
  simpa using F.rect p q ⊤ x

theorem cyl12 (x) :
    F.cut (F.pair p (F.pair q r)) (S.ten.cyl12 _ x) =
      U.ten.cyl12 _ (F.cut (F.pair p q) x) := by
  unfold TensorPP.cyl12
  rw [F.map (F.assoc ..), F.cyl]


theorem cyl13 (x) :
    F.cut (F.pair p (F.pair q r)) (S.ten.cyl13 _ x) =
      U.ten.cyl13 _ (F.cut (F.pair p r) x) := by
  exact (F.map (F.tensor (F.refl p) (F.braid r q)) _).trans
    (congrArg _ (F.cyl12 ..))

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]

/-- Move a label using a plan. -/
def send (m : S.Label X A) : U.Label Y A :=
  m.push (F.cut p)

theorem send_cell (m : S.Label X A) (e) : (F.send p m).cell e = F.cut p (m.cell e) := rfl

theorem send_injective : Function.Injective (F.send (A := A) p) :=
  Meter.push_injective (F.pos p)

theorem send_law (m : S.Label X A) : (F.send p m).law = m.law :=
  m.law_push (F.pos p)

theorem send_map (m : S.Label X A) (f : A → B) (hf : Measurable f) :
    F.send p (m.map f hf) = (F.send p m).map f hf := Meter.push_map ..

theorem send_iso {p q} {i : IsoA X X'} {j : IsoA Y Y'} (h : F.ok p q i j) (m : S.Label X A) :
    F.send q (m.iso i) = (F.send p m).iso j :=
  Meter.ext fun _ _ => F.map h _

theorem send_cyl (m : S.Label X A) :
    F.send (F.pair p q) (m.cyl X') = (F.send p m).cyl Y' :=
  Meter.ext fun _ _ => F.cyl p q _

theorem send_lcyl (m : S.Label X' A) :
    F.send (F.pair p q) (m.lcyl X) = (F.send q m).lcyl Y :=
  Meter.ext fun _ _ => F.lcyl p q _

theorem send_cyl12 (m : S.Label (X ⊗ₒ X') A) :
    F.send (F.pair p (F.pair q r)) (m.cyl12 X'') = (F.send (F.pair p q) m).cyl12 Y'' :=
  Meter.ext fun _ _ => F.cyl12 p q r _

theorem send_cyl13 (m : S.Label (X ⊗ₒ X'') A) :
    F.send (F.pair p (F.pair q r)) (m.cyl13 X') = (F.send (F.pair p r) m).cyl13 Y' :=
  Meter.ext fun _ _ => F.cyl13 p q r _

theorem commute_iff (m : S.Label X A) (n : S.Label X B) :
    (F.send p m).Commute (F.send p n) ↔ m.Commute n :=
  Meter.commute_push_iff (F.pos p)

end Conduit
end OAI.NumberTheory.Langlands.FundamentalCurve.Spec

