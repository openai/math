module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot.Pivot
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.Kite
import OAI.NumberTheory.Langlands.AG.Wing.Stem.CleanChart
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.AG.Affine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Spark.Peg
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ArrowGeom

/-!
# Coordinate wedges for a hot center

Choose readings in the **actual ordinary** coordinates for the gauge block
(or inverse gauge block according to the orientation).
Then the cutters are simply a selection of coordinates.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Exchange

variable {R : Roster} {S : Shape R}

namespace Shape.Rattle.Hot

variable {r : S.Rattle} (z : r.Hot)

open AG.Wing

variable {l : ℕ} (hl : 0 < (l : ℕ∞))

def spoke : Stem (S.table l) z.Strand where
  x i := {
    eval := z.strand hl i
    naturality := by rintro A B x _ φ rfl; exact (z.strand_map hl i x φ).symm
  }

lemma spoke_val {A} (x : S.table l A) :
    (z.spoke hl).ideal.val x = z.burr hl 0 x := by
  rw [burr_zero, Stem.ideal,QIdeal.val_span]
  rfl

private def inversion (S : Shape R) (l : ℕ) : S.table l ⟶ S.table l where
  app {A} x := show S.Matrices (JetRing R.p l A) from x⁻¹
  naturality _ _ := map_inv (Matrices.map _) _

private lemma inversion_open : OpenImm (inversion S l) := by
  have w : inversion S l ≫ inversion S l = 𝟙 _ := by
    ext A x : 2
    exact inv_inv (show S.Matrices _ from x)
  have : IsIso (inversion S l) := ⟨_,w,w⟩
  exact OpenImm.of_isIso _

private def key (u v : Fin R.n) : S.Full l :=
  (⟨.inl (r.right z.h), z.a.y.factor,u,v⟩, ⟨0,by exact_mod_cast hl⟩)

set_option backward.isDefEq.respectTransparency.types false in
private lemma key_inj {u v u' v'} (h : z.key hl u v = z.key hl u' v') :
    u = u' ∧ v = v' := by
  simp [key] at h
  exact h

lemma spoke_clean [Nonempty z.Strand] :
    (z.spoke hl).Clean (Nat.card (S.Full l)) := by
  by_cases h : z.a.y.down
  · refine Stem.clean_coords (inversion_open.comp (S.glyph_open l))
      (r := fun i => z.key hl z.a.y.zeroIdx i.val)
      (fun i j e => Subtype.ext (key_inj z hl e).2) ?_
    intro i
    ext A x : 2
    change probe z.a.y (Gauge.map _ (z.pivot x)) i.val = _
    rw [probe_map,probe,ite_eq_left h]
    exact JetRing.residue_eq hl _
  · refine Stem.clean_coords (S.glyph_open l)
      (r := fun i => z.key hl i.val z.a.y.zeroIdx)
      (fun i j e => Subtype.ext (key_inj z hl e).1) ?_
    intro i
    ext A x : 2
    change probe z.a.y (Gauge.map _ (z.pivot x)) i.val = _
    rw [probe_map,probe,ite_eq_right h]
    exact JetRing.residue_eq hl _

lemma spoke_keeps (iv : Invariant) :
    (S.dance l).gd.KeepsIdeal (z.spoke hl).ideal := by
  ext A a : 1
  change (z.spoke hl).ideal.val a.2 =
    (z.spoke hl).ideal.val (S.castAct l a.1 a.2)
  rw [spoke_val,spoke_val]
  exact z.burr_act hl iv a.1 a.2 (dvd_zero _) (dvd_zero _)

/-- Spoke plus vertical cutter at depth d. -/
def wheel (d : ℕ+) : Stem (Layer.plain S l).space (Option z.Strand) where
  x := fun b => Option.elim b (S.clip l d)
    (fun i => ((z.spoke hl).x i).pull ((Layer.plain S l).base ≫ S.page l))

def kite (d : ℕ+) : Kite S z.Strand l where
  base := z.spoke hl
  F := {
    w := z.wheel hl d
    sp := S.flam l
    none_sp := by
      ext A a : 2
      change (core.proj R.p A).hom ((0 : R.Coord A) ^ d.val) = 0
      rw [zero_pow d.pos.ne',map_zero]
    some_sp := by
      intro i
      ext A a : 2
      change z.strand hl i ((inv (S.script l) ≫ S.page l).app a) = _
      rw [← S.script_proj,IsIso.inv_hom_id_assoc]
      rfl
  }

lemma wheel_val (d : ℕ+) {A} (x : (Layer.plain S l).space A) :
    (z.wheel hl d).ideal.val x =
      z.burr hl ((core.proj R.p A) ((show R.Coord A from x.1)^d.val)) ((S.page l).app x.2) := by
  rw [burr_eq,Stem.ideal,QIdeal.val_span]
  congr 1
  ext
  constructor
  · rintro ⟨(_|i), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i,rfl⟩
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some i,rfl⟩

lemma kite_above (d : ℕ+) {m : ℕ} (le : l ≤ m) :
    (z.kite (hl.trans_le (by exact_mod_cast le)) d).Above (z.kite hl d) le := by
  rintro (_|i) <;> ext A x : 2
  · rfl
  · exact congrArg (fun v : Gauge R.n R.E A => probe z.a.y v i.val)
      (page_lower z hl (by exact_mod_cast le) x.2)

variable {A : Ordnance S} {o : r.Spark A}

def depth (w : o.Valid) : ℕ+ :=
  ⟨o.order z.i, w.pos _ _ z.h⟩

lemma wheel_keeps (w : o.Valid) (iv : Invariant) {C}
    (t : R.Coord C) (x : S.atlas l C) {q : S.inputs C} {a : S.Actor l C}
    (h : a.Fits q) (e : S.inputs C) (eq : q = A.T.nudge A.N 0 t e) :
    (z.wheel hl (z.depth w)).ideal.val (t,x) =
      (z.wheel hl (z.depth w)).ideal.val (t,h.act x) := by
  subst q
  erw [wheel_val,wheel_val]
  exact z.burr_perfect_act hl iv h x (t := o.peg z t)
    ⟨_,(w.preLead_eq ..).symm⟩ ⟨_,(w.postLead_eq ..).symm⟩

lemma kite_keeps (w : o.Valid) (iv : Invariant) :
    (Kite.air A.T l).KeepsIdeal (z.kite hl (z.depth w)).F.w.ideal := by
  ext C a : 1
  exact z.wheel_keeps hl w iv a.src.1 a.src.2 a.fits 0 (A.T.nudge_zero ..).symm

lemma kite_good [Nonempty z.Strand] (w : o.Valid) (iv : Invariant)
    (aff : IsAffine (Layer.plain S l).space) :
    (z.kite hl (z.depth w)).Good A.T (z.depth w) where
  level := by exact_mod_cast hl
  clip := rfl
  flam := rfl
  clean := z.spoke_clean hl
  keeps := z.spoke_keeps hl iv
  surcharge := (z.kite_keeps hl w iv).surcharge
  ramp := Fire.ramp_of_keepsIdeal _ (z.kite_keeps hl w iv)
    (((Layer.plain S l).reframe A.T).coax_affine_src.isAffine aff)

theorem kite_strong [Nonempty z.Strand] (w : o.Valid) (iv : Invariant)
    (aff : ∀ l, IsAffine (Layer.plain S l).space) :
    (z.kite hl (z.depth w)).Strong A.T (z.depth w) where
  toGood := z.kite_good hl w iv (aff _)
  lift le := ⟨_,z.kite_good _ w iv (aff _),z.kite_above hl _ le⟩

end Shape.Rattle.Hot

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
