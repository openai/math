module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Spark
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.ModelAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Ordinary
public import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-!
# Hot pivot ideals

Residue coordinates for the vertical center at a hot pair.
Invariant when left and right marks have a common peg divisor.
Also ordinary (nonperfected) probe coordinates for smoothness.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Exchange

variable {R : Roster} {S : Shape R}

namespace Shape.Rattle.Hot

variable {r : S.Rattle} (z : r.Hot)

section Rings
variable {A B : Type} [CommRing A] [CommRing B]

def pivot (x : S.Matrices A) : Gauge R.n R.E A :=
  (x z.i).before (.inl ((r.tip z.i).snd z.h))

lemma pivot_map (x : S.Matrices A) (f : A →+* B) :
    z.pivot (Matrices.map f x) = Gauge.map f (z.pivot x) := rfl

lemma center_act (iv : Invariant) {q : S.Panel → A} {a : S.Changes A}
    (f : A →+* B) (h : a.Fit q) (x : S.Matrices A) {t : B}
    (e : t ∣ f (q (r.left z.h))) (e' : t ∣ f (q (r.right z.h))) (F) :
    center z.a.x z.a.y t (Gauge.map f (z.pivot x)) =
      center z.a.x z.a.y t (Gauge.map f (z.pivot (h.act F x))) := by
  let i := (r.tip z.i).fst z.h
  let j := (r.tip z.i).snd z.h
  let P := (h.actor z.i).edge (.inl i)
  let Q := (h.actor z.i).edge (.inl j)
  have g : z.pivot (h.act F x) = P.dst * z.pivot x * (Q.src)⁻¹ := rfl
  rw [← (r.tip z.i).word_fst z.h, ← (r.tip z.i).word_snd z.h]
  refine iv ?_ e e' (Step.Edge.map f rfl P) (Step.Edge.map f rfl Q) ?_
  · exact (congrArg Step.rank ((r.tip z.i).word_snd z.h)).trans z.a.ry
  · change Gauge.map f P.dst * _ = _ * Gauge.map f Q.src
    rw [← map_mul, ← map_mul,g,inv_mul_cancel_right]

end Rings

abbrev Strand := z.a.x.BlockIdx z.a.y.factor z.a.y.down

variable {l : ℕ∞} (hl : 0 < l) {A B : R.Alg}

def g (hl : 0 < l) (x : S.table l A) : Gauge R.n R.E A :=
  Gauge.map (JetRing.residue hl) (z.pivot x)

/-- Ideal of a hot center, on ordinary coordinates. -/
def burr (t : A) (x : S.table l A) : Ideal A :=
  center z.a.x z.a.y t (z.g hl x)

/-- Affine-space coordinates for the horizontal piece of the ideal. -/
def strand (i : z.Strand) (x : S.table l A) : A :=
  probe z.a.y (z.g hl x) i.val

lemma burr_eq (t : A) (x : S.table l A) :
    z.burr hl t x = Ideal.span (insert t (Set.range (z.strand hl · x))) := by
  unfold burr center strand
  rw [Set.image_eq_range]
  rfl

lemma burr_zero (x : S.table l A) :
    z.burr hl 0 x = Ideal.span (Set.range (z.strand hl · x)) := by
  rw [burr_eq,Ideal.span_insert, Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq]

lemma burr_of_empty [IsEmpty z.Strand] (t : A) (x : S.table l A) :
    z.burr hl t x = Ideal.span {t} := by
  rw [burr_eq,Set.range_eq_empty]
  simp

lemma g_map (x : S.table l A) (φ : A ⟶ B) :
    z.g hl ((S.table l).map φ x) = Gauge.map φ.hom.toRingHom (z.g hl x) := by
  change Gauge.map _ (z.pivot (Matrices.map _ _)) = _
  erw [pivot_map]
  exact congrArg (fun f => Gauge.map f (z.pivot x)) (show
    (JetRing.residue hl).comp (JetRing.map φ.hom.toRingHom) =
      φ.hom.toRingHom.comp (JetRing.residue hl) from
        RingHom.ext fun _ => JetRing.residue_map ..)

lemma burr_map (x : S.table l A) (φ : A ⟶ B) (t) :
    (z.burr hl t x).map φ.hom = z.burr hl (φ t) ((S.table l).map φ x) := by
  unfold burr
  rw [g_map]
  exact map_center _ _ _ _ φ.hom.toRingHom

lemma strand_map (i : z.Strand) (x : S.table l A) (φ : A ⟶ B) :
    z.strand hl i ((S.table l).map φ x) = φ (z.strand hl i x) := by
  unfold strand
  rw [g_map,probe_map]
  rfl

lemma g_lower {m} (le : l ≤ m) (x : S.table m A) :
    z.g hl ((S.tableLower le).app x) = z.g (hl.trans_le le) x := by
  change Gauge.map _ (z.pivot (Matrices.map _ _)) = _
  erw [pivot_map]
  exact congrArg (fun f => Gauge.map f (z.pivot x)) (show
    (JetRing.residue hl).comp (JetRing.lower le) =
      JetRing.residue (hl.trans_le le) from
        RingHom.ext fun _ => JetRing.residue_lower (h := hl) ..)

lemma page_lower {m} (le : l ≤ m) (x : S.atlas m A) :
    z.g hl ((S.page l).app ((S.forget le).app x)) =
      z.g (hl.trans_le le) ((S.page m).app x) := by
  change z.g hl ((S.forget le ≫ S.page l).app x) = _
  rw [← page_tableLower]
  exact g_lower ..

lemma burr_act (iv : Invariant) {q : S.Panel → A}
    (a : S.fitsOrd l q) (x : S.table l A) {t}
    (e : t ∣ q (r.left z.h)) (e' : t ∣ q (r.right z.h)) :
    z.burr hl t x = z.burr hl t (S.castAct l a x) := by
  have dv (j) (eq : t ∣ q j) : t ∣ JetRing.residue hl (S.tagsOrd l q j) := by
    rw [tagsOrd,JetRing.residue_of]
    change t ∣ WittVector.constantCoeff ((R.p : WittVector R.p A) - WittVector.teichmuller _ (q j))
    rw [map_sub,map_natCast]
    change t ∣ (R.p : A) - q j
    exact dvd_sub (show t ∣ (R.p : A) by rw [ZeroCast.eq_zero A R.p]; exact dvd_zero _) eq
  exact z.center_act iv _ a.property x (dv _ e) (dv _ e') _

set_option backward.isDefEq.respectTransparency.types false in
lemma burr_perfect_act (iv : Invariant) {q : S.inputs A} {a : S.Actor l A}
    (h : a.Fits q) (x : S.atlas l A) {t : R.Coord A}
    (e : t ∣ q (r.left z.h)) (e' : t ∣ q (r.right z.h)) :
    z.burr hl (core.proj R.p _ t) ((S.page l).app x) =
      z.burr hl (core.proj R.p _ t) ((S.page l).app (h.act x)) := by
  change z.burr hl _ ((S.table l).map (core.proj R.p A) x) =
    z.burr hl _ ((S.table l).map (core.proj R.p A) (h.act x))
  rw [← burr_map,← burr_map]
  exact congrArg _ (z.burr_act hl iv ⟨a,h⟩ x e e')

end Shape.Rattle.Hot

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
