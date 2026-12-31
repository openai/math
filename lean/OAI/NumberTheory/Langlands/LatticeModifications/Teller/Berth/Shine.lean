module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth.Glint
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-!
# The seed yaw interpretation of mark translation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth

open PIT Wall DG _root_.CategoryTheory _root_.Filter

variable {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {Q : Counter S σ} {M : Machine I}
    (b : Berth M D Q)

variable {n : ℕ} {Y : Mint b.B.reader.heart}
  {Z : b.B.seeds.Rep (b.B.test.Rep Y.metal.C).Obj}

abbrev shift (d : Q.E) : b.B.seeds.Map b.B.seeds :=
  (DG.Graph.Map.id _).box (PIT.relief.add _ (-b.bill d))

variable {b} {d : Q.E}

abbrev Glint.tug (g : b.Glint d) (x) : b.B.seeds.edge x ((b.shift d).obj x) :=
  .vertical _ ⟨by change b.B.edict.head.eff (x.2 - (x.2 + -b.bill d)); simpa using g.eff⟩

omit [Finite σ] in
lemma shift_plate (b : Berth M D Q) (d x p) :
    b.B.plate x (b.behind d p).val = b.B.plate ((b.shift d).obj x) p.val := by
  refine Sheet.ext rfl ?_
  suffices y : (b.B.grove.sheet ((b.shift d).obj x)).tag =
      (b.B.grove.sheet x).tag + .pure (-b.bill d) by
    change 0 + (b.B.grove.sheet x).tag + (p.val.tag + .pure (-b.bill d)) =
      0 + (b.B.grove.sheet ((b.shift d).obj x)).tag + p.val.tag
    rw [y]; abel
  exact Entry.ext (add_zero _).symm (add_zero _).symm rfl

omit [Finite σ] in
lemma shift_live (b : Berth M D Q) {d x p} :
    b.B.roll.live ((b.shift d).obj x) p ↔ b.B.roll.live x (b.behind d p) := by
  simp only [Playbill.roll, b.shift_plate]

abbrev swi (b : Berth M D Q) (d x p) :
    b.B.roll.obj x (b.behind d p) ≅ b.B.roll.obj ((b.shift d).obj x) p :=
  eqToIso (congrArg b.B.reader.obj (b.shift_plate d x p))

/-- Seed-level yaw identification for marking. -/
structure Shine (g : b.Glint d) (u : b.Exposure Y Z) where
  iso : Z.post (b.core Y d).h ≅ Z.pre (b.shift d)
  vertical (x) : (b.core Y d).arrow (Z.obj x) ≫ iso.hom.app x = Z.map (g.tug x)
  glow (x p) (l : b.B.roll.live x (b.behind d p)) :
    ((b.observe Y).map (iso.hom.app x)).app p ≫ (u.window (b.shift_live.mpr l)).hom =
      (g.tilted u l).hom ≫ Y.up.map (b.swi d x p).hom

namespace Glint

omit [AddCommGroup D] in
lemma through (r : Reader M D) {a b a' b'} (ea : a = a') (eb : b = b')
    {f : MX M a.box b.box} {g : MX M a'.box b'.box} (ef : HEq f g) :
    r.map a b f ≫ eqToHom (congrArg r.obj eb) =
      eqToHom (congrArg r.obj ea) ≫ r.map a' b' g := by
  subst a' b'; rw [eq_of_heq ef]; simp

def swipe [CastLaw] (h : b.On n) (g : b.Glint d) :
    (b.B.roll.via (g.leans.wind (-b.bill d))).Match (b.B.roll.pre (b.shift d)) where
  live l := b.shift_live.mp l
  iso x p _ := b.swi d x p
  test x p q k l r := by
    have m := g.leans.go (-b.bill d) (b.B.edict.program.go_rep k)
    refine (congrArg (· ≫ (b.swi d x q).hom)
      (h.stocked.cast.map x m (b.shift_live.mp l) (b.shift_live.mp r))).trans ?_
    exact through _ (b.shift_plate d x p) (b.shift_plate d x q) HEq.rfl
  edge {x y} e p _ _ := by
    apply through _ (b.shift_plate d x p) (b.shift_plate d y p)
    cases e <;> rfl

variable [CastLaw]

def slip (h : b.On n) (g : b.Glint d) (u : b.Exposure Y Z) :
    ((b.B.roll.pre (b.shift d)).post Y.up).Frame
      ((Z.post (b.core Y d).h).post (b.observe Y)) :=
  ((u.via (g.leans.wind (-b.bill d))).ofIso
    (Graph.Rep.isoMk (fun x => g.probe.sign (Z.obj x)) (by
      intro x y e
      ext p
      exact g.probe.natural (Z.map e) p))).restrict ((g.swipe h).post Y.up)

set_option backward.isDefEq.respectTransparency.types false in
omit [Finite σ] [CastLaw] in
lemma stroke (g : b.Glint d) (x p) :
    b.B.reader.map (b.B.plate x p.val) (b.B.plate x (b.behind d p).val)
      (MX.id _ _) ≫ (b.swi d x p).hom = b.B.roll.stroke (g.tug x) p := by
  suffices z : b.B.stampMX (b.B.grove.mx _ (g.tug x)) p.val =
      MX.id _ (b.B.plate x p.val).box by
    rw [← Category.id_comp (b.B.roll.stroke _ _)]
    exact through _ rfl (b.shift_plate d x p) (heq_of_eq z.symm)
  suffices z : b.B.grove.mx _ (g.tug x) = MX.id _ (b.B.grove.sheet x).box by
    unfold Playbill.stampMX
    erw [z,MX.wl_id,MX.wr_id]
    rfl
  funext i j k l
  cases k; cases l
  simp only [MX.id, Mat.id, Mat.rows, onlyAt]
  rfl

variable [Test.PushLaw]

/-- One observation of the alignment with the seed arrow. -/
lemma relief_edge (h : b.On n) (g : b.Glint d) (u : b.Exposure Y Z) {x p}
    (l : b.B.roll.live x p) (r : b.B.roll.live x (b.behind d p)) :
    ((b.observe Y).map ((b.core Y d).arrow (Z.obj x))).app p ≫
        (g.tilted u r).hom ≫ Y.up.map (b.swi d x p).hom =
      ((b.observe Y).map (Z.map (g.tug x))).app p ≫ (u.window (b.shift_live.mpr r)).hom := by
  rw [← Category.assoc,g.reveal u h l r]
  refine (Category.assoc ..).trans ?_
  have i := (Y.up.map_comp ..).symm.trans (congrArg Y.up.map (g.stroke x p))
  refine (congrArg ((u.window l).hom ≫ ·) i).trans ?_
  exact (u.naturality (g.tug x) p l (b.shift_live.mpr r)).symm

variable [RoofLaw]

theorem shine (h : b.On n) (g : b.Glint d) (u : b.Exposure Y Z) :
    Nonempty (Shine g u) := by
  have c := h.stocked.correct
  let P := b.B.test.portrait Y.metal
  have w : P.Clean := Test.clean c.rich.resolves
  have a : P.Positive ((b.B.roll.pre (b.shift d)).post Y.up) :=
    ⟨fun x => c.tail _,fun {_ _} _ => (Y.lift _).2⟩
  obtain ⟨e,he⟩ := w.agree (x := Z.post (b.core Y d).h) (y := Z.pre (b.shift d)) a
    (g.slip h u) (u.pre _)
  have glow (x p) (r : b.B.roll.live x (b.behind d p)) :
      ((b.observe Y).map (e.hom.app x)).app p ≫ (u.window (b.shift_live.mpr r)).hom =
        (g.tilted u r).hom ≫ Y.up.map (b.swi d x p).hom :=
    he x p (b.shift_live.mpr r)
  refine ⟨⟨e,fun x => ?_, glow⟩⟩
  have l x : P.Lit (Z.obj x) := w.lit c.positive (u.vertex _)
  apply w.faithful (l x) (l _)
  have t : ∀ᶠ p in P.high, _ := h.tail x d
  refine t.mono ?_
  rintro p ⟨l,r⟩
  rw [Functor.map_comp,NatTrans.comp_app, ← cancel_mono (u.window (b.shift_live.mpr r)).hom,
    Category.assoc]
  refine (congrArg (fun k => ((b.observe Y).map ((b.core Y d).arrow (Z.obj x))).app p ≫ k)
    (glow x p r)).trans ?_
  exact g.relief_edge h u l r

end Glint
end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth
