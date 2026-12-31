module

public import OAI.NumberTheory.Langlands.LatticeModifications.LooseSeed
public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Enrich
public import OAI.NumberTheory.Langlands.LatticeModifications.LeaseScan
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Arrows
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Scans

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

open _root_.CategoryTheory DG Emission PIT Supply Filter FullTest Licence

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Port K T)

def Alike {i j} (f g : P.ShotL i j) : Prop :=
  ∀ᶠ k in P.U.f, (P.v.lamp k).eye.map (f.val k).arr = (P.v.lamp k).eye.map (g.val k).arr

namespace Inlay

abbrev shotModule {M : Machine I} {a b : Grain M.N} : Module ℚ (Shoot M a b) :=
  inferInstanceAs (Module ℚ (∀ _, Ent _ _ _ _))

attribute [local instance] shotModule

def carrier (i j) : Submodule ℚ (P.ShotL i j) where
  carrier := {f | f.mx.Uses P.U P.H.region ∧
    (¬ i.val.width ≤ j.val.width → f = 0)}
  zero_mem' := ⟨MX.uses_zero, fun _ => rfl⟩
  add_mem' := fun hx hy => ⟨hx.1.add hy.1, fun n => by rw [hx.2 n, hy.2 n, add_zero]⟩
  smul_mem' := fun c _ hx => ⟨hx.1.smul c, fun n => by rw [hx.2 n, smul_zero]⟩

def ink (i j) : Submodule ℚ (carrier P i j) where
  carrier := {f | (stock P (fun _ => True)).Null f.val.mx}
  zero_mem' := Stock.Null.same (.of_forall fun _ _ => rfl)
  add_mem' := fun hx hy => Stock.Null.add hx hy
  smul_mem' := fun c _ hx => Stock.Null.smul hx c

abbrev project (i j) := (ink P i j).mkQ

variable {P} {i j : P.VL}

def lift (f : P.EdgeL i j) : carrier P i j :=
  ⟨f.shoot, f.supports.mono (fun _ m _ _ _ => m), fun n => (n f.width).elim⟩

theorem full (h : i.val.width ≤ j.val.width) :
    Function.Surjective (fun f : P.EdgeL i j => project P i j (lift f)) := by
  intro x
  obtain ⟨y, rfl⟩ := (ink P i j).mkQ_surjective x
  exact ⟨⟨y.val, h, Eventually.mono y.prop.1 (fun k m => m (P.v.mask k) () ())⟩, rfl⟩

theorem alike (π) (f g : P.ShotL i j) :
    P.Alike f g ↔ (stock P π).Null (f.mx - g.mx) := by
  have e (k) := ((P.v.lamp k).eye.map_sub (f.val k).arr (g.val k).arr)
  constructor <;> intro h
  · exact h.mono fun k m _ _ _ => (e k).trans (sub_eq_zero.mpr m)
  · exact h.mono fun k m => sub_eq_zero.mp ((e k).symm.trans (m (P.v.mask k) () ()))

theorem projected (x y : carrier P i j) :
    P.Alike x.val y.val ↔ project P i j x = project P i j y :=
  (alike _ _ _).trans (Submodule.Quotient.eq (ink P i j)).symm

def space (P : Port K T) (i j : P.VL) : EdgeSpace (P.EdgeL i j) where
  V := carrier P i j ⧸ ink P i j
  vec f := project P i j (lift f)
  represents x hx := by
    by_cases h : i.val.width ≤ j.val.width
    · exact full h x
    obtain ⟨y, rfl⟩ := (ink P i j).mkQ_surjective x
    have y0 : y = 0 := Subtype.ext (y.prop.2 h)
    exact (hx (by rw [y0, map_zero])).elim

end Inlay

open Inlay

/-- Germs of supported graded arrows read in the viewer. -/
def pigment : Enrichment P.seedL := space P

theorem pigment_incl (i j : P.V) :
    Function.Surjective (fun f : P.Edge i j => P.inclL.map f) :=
  fun f => ⟨⟨f.shoot, f.width, f.supports⟩, rfl⟩

variable {P} {i j : P.VL}

abbrev pigmentVec (f : P.EdgeL i j) := (P.pigment i j).vec f

theorem pigment_full (h : i.val.width ≤ j.val.width) :
    Function.Surjective (P.pigment i j).vec := full h

theorem pigment_eq (f g : P.EdgeL i j) :
    P.Alike f.shoot g.shoot ↔ pigmentVec f = pigmentVec g :=
  projected (lift f) (lift g)

attribute [local instance] shotModule

theorem pigment_zero (f : P.EdgeL i j) :
    P.Alike f.shoot 0 ↔ pigmentVec f = 0 :=
  projected (lift f) 0

theorem pigment_add (f g h : P.EdgeL i j) :
    P.Alike f.shoot (g.shoot+h.shoot) ↔ pigmentVec f = pigmentVec g + pigmentVec h :=
  projected (lift f) (lift g + lift h)

namespace Inlay

omit [Serre.Available] in
private lemma through {E V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module ℚ V] [Module ℚ W] {v : E → V} {a : E → W} (h : Function.Surjective v)
    (k : ∀ e f g, v e = v f + v g → a e = a f + a g) :
    ∃ T : V →ₗ[ℚ] W, ∀ e, T (v e) = a e := by
  choose s r using h
  let G : V →+ W := AddMonoidHom.mk' (fun x => a (s x)) (fun _ _ => k _ _ _ (by rw [r, r, r]))
  refine ⟨G.toRatLinearMap, fun e => ?_⟩
  exact ((k e (s (v e)) (s 0) (by rw [r, r, add_zero])).trans
    (show G (v e) + G 0 = G (v e) by rw [map_zero, add_zero])).symm

lemma stroke_add (π) (e f g : P.EdgeL i j)
    (h : pigmentVec e = pigmentVec f + pigmentVec g) (p) :
    (rollLL P π).stroke e p = (rollLL P π).stroke f p + (rollLL P π).stroke g p := by
  refine Eq.trans ?_ ((stock P π).see_add (p := P.plateL i p.val) (q := P.plateL j p.val)
    (P.stampMXL f.shoot p.val) (P.stampMXL g.shoot p.val))
  have a : (stock P π).Null (e.shoot.mx - (f.shoot.mx + g.shoot.mx)) :=
    (alike π _ _).mp ((pigment_add e f g).mpr h)
  have b := (a.wl P.bill.stamp.batch).wr p.val.box
  rw [MX.wl_sub, MX.wl_add, MX.wr_sub, MX.wr_add] at b
  exact Stock.see_eq (p := P.plateL i p.val) (q := P.plateL j p.val)
    (S := stock P π) (f := P.stampMXL e.shoot p.val) b

end Inlay

theorem pigment_acts [CanvasLaw]
    {π} {L : Lab P.F} {b : ℕ} {m : Seal.Mode} {V : L.Venue}
    {g : P.seedL.Rep V.C.Obj} (h : Lease (studioLL P π) L b m V g) :
    Acts g P.pigment := by
  obtain ⟨s, d⟩ := h.scan
  intro (i : P.VL) (j : P.VL)
  by_cases w : i.val.width ≤ j.val.width
  · refine through (pigment_full w) ?_
    intro e f g a
    apply d.eq
    filter_upwards [d.live i, d.live j] with p x y
    refine ⟨_, d.stroke e x y, ?_⟩
    rw [stroke_add π e f g a p]
    exact d.add (d.stroke f x y) (d.stroke g x y)
  · exact ⟨0, fun e => (w e.width).elim⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
