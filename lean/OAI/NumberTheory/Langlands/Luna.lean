module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Braid
public import OAI.NumberTheory.Langlands.LatticeModifications.Snap
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
import OAI.NumberTheory.Langlands.LatticeModifications.Raft
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Skiff.Trim.Rowlock
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Orbit
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts

/-!
# Carry a spectator path through a chamber

Disjoint moon and wire changes commute on a stamp rail.
Thus an iso witnessed by a leap (and invertible at all payloads)
acts on a restricted payload functor. Handles the issue that
only **loaded** payloads carry the intended square. Conjugate by
the unloader; the action on loaded payloads is unchanged.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac
open Bench Bench.Thread _root_.CategoryTheory Filter

/-- A car and a wire, crossing. -/
private theorem switch (B : Bench) {G : Type} [AddCommGroup G] (R : Graded B.N G)
    {g h : G} {X X' Y Y' : B.N}
    (f : Ent R B.A ⟨g, X⟩ ⟨h, X'⟩) (t : B.Arr Y Y')
    {r s} (a : B.s.Supports r f.arr) (b : B.s.Supports s t) (d : Disjoint r s) :
    Ent.seq (x := ⟨g, X ⊗ₒ Y⟩) (y := ⟨h, X' ⊗ₒ Y⟩) (z := ⟨h, X' ⊗ₒ Y'⟩)
      (f.whiskR Y) (Ent.ofEq _ _ rfl (B.A.wl X' t)) =
    Ent.seq (x := ⟨g, X ⊗ₒ Y⟩) (z := ⟨h, X' ⊗ₒ Y'⟩) (y := ⟨g, X ⊗ₒ Y'⟩)
      (Ent.ofEq _ _ rfl (B.A.wl X t)) (f.whiskR Y') := by
  unfold Ent.seq Ent.ofEq
  rw [Car.thenTo_regrade, Car.regrade_thenTo, ← Car.whiskL_pure, ← Car.whiskL_pure]
  exact Car.interchange _ _ _ _ (a.commute (b.seq (B.s.supports_passive ..)) d)

variable {I D : Type} {M : Machine I} {H : Hedge M} [AddCommGroup D]

private theorem serial (o : H.Open) {a b c} (f : H.Arrow a b) (g : H.Arrow b c) :
    H.Legal (f.shoot.seq g.shoot) where
  width := f.legal.width.mp <| g.legal.width.mono fun _ h k => k.trans h
  accepts := by rw [o]; exact .of_forall fun _ => trivial
  supports := (f.legal.supports.and g.legal.supports).mono fun _ h =>
    h.1.seq <| (h.2.wr _).seq <| Stored.supports_passive ..

variable (o : H.Open)
    {C : Type*} [Category* C] {eff : D → Prop}
    {y : (H.grove.seeds eff).Rep C}

abbrev jumper (y : (H.grove.seeds eff).Rep C) (d : D)
    {a b : H.grove.V} (f : H.Arrow a.1 b.1) :
    y.obj (a, d) ⟶ y.obj (b, d) :=
  y.map (@DG.Graph.BoxEdge.horizontal H.grove.graph (relief eff) a b f d)

include o in
private theorem horiz_square (h : Rivet y) (d : D) (a b c e : H.grove.V)
    (f : H.Arrow a.1 b.1) (g : H.Arrow b.1 e.1)
    (r : H.Arrow a.1 c.1) (s : H.Arrow c.1 e.1)
    (p : Shoot.Same H.st.U (f.shoot.seq g.shoot) (r.shoot.seq s.shoot)) :
    jumper y d (a := a) (b := b) f ≫ jumper y d (b := e) g =
      jumper y d (b := c) r ≫ jumper y d s := by
  trans jumper y d ⟨_, serial o r s⟩
  · exact h.seq p
  · exact (h.seq (.of_forall fun _ => rfl)).symm

theorem Rivet.load_square (h : Rivet y)
    (d : D) (a b : H.grove.V) (f : H.Arrow a.1 b.1)
    {s t : Coast M.bench}
    (hf : ∀ᶠ i in H.st.U.f, (M.bench i).s.Supports (s i) (f.shoot.val i).arr)
    (hs : ∀ᶠ i in H.st.U.f, Disjoint (s i) (t i))
    (X Y : H.thread) (g : Arr X Y) (hg : Supported t g)
    (leg : Supported H.region g) :
    jumper y d (a := H.attach a X) (b := H.attach b X) (o.spectate f X.1) ≫
      y.map (o.load (b, d) X Y g leg) =
    y.map (o.load (a, d) X Y g leg) ≫
      jumper y d (a := H.attach a Y) (b := H.attach b Y) (o.spectate f Y.1) := by
  apply horiz_square o h d (H.attach a X) (H.attach b X) (H.attach a Y) (H.attach b Y)
  exact (hf.and (hg.and hs)).mono fun i ⟨h₁, h₂, h₃⟩ => switch _ _ _ _ h₁ h₂ h₃

namespace Skiff.Trim

variable {v w : Skiff I D} (a : v.Trim H) (b : w.Trim H)
    (h : Rivet y) {r : Coast M.bench} (l : Inlet H.st.U M.bench r H.region)

abbrev boarded (X : H.thread) : H.thread := tUnit H.thread ⊗ₒ X

variable
    (j : ∀ X : H.thread, a.beam y (boarded X) ≅ b.beam y (boarded X))

include h

/-- Conjugate a natural action by unloaders; the conjugate coincides on loaded cargo. -/
theorem descend
    (natural : ∀ (X Y : H.thread) (f : Arr X Y) (g : Supported r f),
      (j X).hom ≫ y.map (o.load (b.base eff) X Y f (l.support g)) =
      y.map (o.load (a.base eff) X Y f (l.support g)) ≫ (j Y).hom) :
    ∃ i : a.lo o y l ≅ b.lo o y l, ∀ X, i.hom.app (boarded X) = (j X).hom := by
  let A := a.unloaded o h
  let B := b.unloaded o h
  let t (X : H.thread) := (A X).symm ≪≫ j X ≪≫ B X
  have eq (X) : (A X).hom ≫ (t X).hom = (j X).hom ≫ (B X).hom :=
    (A X).hom_inv_id_assoc _
  have sq {X Y} (e : (raft H.st.U M.bench r).edge X Y) :
      (a.lo o y l).map e ≫ (t Y).hom = (t X).hom ≫ (b.lo o y l).map e := by
    obtain ⟨f, g⟩ := e
    have a1 := a.unloaded_load o h X Y f (l.support g)
    have b1 := b.unloaded_load o h X Y f (l.support g)
    change a.ply o y X Y f (l.support g) ≫ _ = _ ≫ b.ply o y X Y f (l.support g)
    erw [← cancel_epi (A X).hom, ← Category.assoc, ← a1, Category.assoc, eq,
      ← Category.assoc, ← natural X Y f g, Category.assoc, b1, ← Category.assoc,
      ← eq, Category.assoc]
  refine ⟨DG.Graph.Rep.isoMk t sq, fun X => ?_⟩
  have s : (A X).hom ≫ (t X).hom = (t (boarded X)).hom ≫ (B X).hom :=
    sq (X := boarded X) (Y := X) ⟨fun _ => _,
      .of_forall fun i => (M.bench i).s.supports_passive _ (tLUnit _).hom⟩
  exact (cancel_mono (B X).hom).mp (s.symm.trans (eq X))

end Skiff.Trim
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

/-!
# Moon action in a Year chamber

Vacancy tickets natural on wires supported in a reserved bank of the seed region.
Also see the orbit theorem for the easier iso-only result.

-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open LatticeModifications PIT Emission Bench Thread Caravel
open _root_.CategoryTheory Filter Rod
open scoped Ac

section
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {S : Theme I}
  {U : UFrame I} {x : Years K S} {F : Supply.Face} {m : S.Records} {p : x.Buttons} {s : ℕ → ℕ}
  [SnapLaw]
  (h : x.Grown U p s F m)
  (w : x.Windward U F m .direct)

include h w

/-- Through a specified leap, carrying along any spectator. -/
theorem moon_step {r R : Coast x.waters} (hr : x.Sounding U r) (hR : x.Sounding U R)
    (disj : ∀ᶠ i in U.f, Disjoint (r i) (R i))
    {a b : Aglet I} (ha : Live U x F m a) (hb : Live U x F m b) (e : a.width = b.width)
    (f : Shoot (x.machine m) (a.root _) (b.root _)) (hf : f.Rises U R) :
    ∃ j : ha.littoral .direct hr ≅ hb.littoral .direct hr,
      ∀ X : Cord U x,
        let Y := tUnit _ ⊗ₒ X
        ∃ g : (net U x F m).edge (seed ha Y) (seed hb Y),
          g.shoot = f.spectate X.1 ∧ (gen U x F m).map g = j.hom.app Y := by
  obtain ⟨_, h⟩ := h
  let o := x.portOpen U F m
  let uno : Cord U x := tUnit _
  let arrow : (net U x F m).edge (seed ha uno) (seed hb uno) :=
    ⟨f, hf.legal o hR⟩
  let ar (X : Cord U x) : (net U x F m).edge (seed ha (uno ⊗ₒ X)) (seed hb (uno ⊗ₒ X)) :=
    o.spectate arrow X.1
  let inv (X) : IsIso ((gen U x F m).map (ar X)) :=
    SnapLaw.snapping h .direct (ar X) e rfl (hf.spectate X.1) 0
  let j (X) := asIso ((gen U x F m).map (ar X))
  obtain ⟨i, acts⟩ := Skiff.Trim.descend o ha hb w hr j fun X Y t g =>
    Rivet.load_square o w 0 (seed ha uno) (seed hb uno) arrow hf.supported
      (disj.mono fun _ e => e.symm) X Y t g (hr.support g)
  exact ⟨i, fun X => ⟨ar X, rfl, (acts X).symm⟩⟩

theorem moon_vac {r : Coast x.waters} (hr : Reserve x U r)
    {a b : Aglet I} (ha : Live U x F m a) (hb : Live U x F m b) (e : a.width = b.width) :
    Nonempty (ha.littoral .direct hr.inlet ≅ hb.littoral .direct hr.inlet) := by
  let R : Coast x.waters := fun i => x.portside i \ r i
  let Ready (c : Aglet I) := (hedge U x F m).Ready c ∧ c.width = b.width
  let live {c} (k : Ready c) : Live U x F m c := ⟨k.1.usage, k.1.width⟩
  let L := Libration (M := x.machine m) U R (fun c => c.root _) Ready
  have ride : L a b := by
    obtain ⟨_, h⟩ := h
    exact Hedge.librateAglet (H := hedge U x F m)
      h.aboard.stock h.scenery.rolesSeed.has h.aboard.toFoundation.wealth hr.gap _
      ⟨ha.usage, ha.width⟩ ⟨hb.usage, hb.width⟩ e rfl
  suffices ∀ {c d}, L c d → ∀ (p : Live U x F m c) (q : Live U x F m d),
    Nonempty (p.littoral .direct hr.inlet ≅ q.littoral .direct hr.inlet) from this ride ha hb
  intro c d go
  induction go with
  | refl => exact fun _ _ => ⟨Iso.refl _⟩
  | step ha hb f hf =>
    intro p q
    have low : x.Sounding U R := .of_forall fun _ => sdiff_le
    obtain ⟨i, _⟩ := moon_step h w hr.inlet low (.of_forall fun _ => disjoint_sdiff_self_right)
      p q (ha.2.trans hb.2.symm) f hf
    exact ⟨i⟩
  | symm _ ih => exact fun p q => (ih q p).map Iso.symm
  | trans g _ i j =>
    intro p q
    obtain ⟨k⟩ := i p (live g.ends.2)
    exact (j (live g.ends.2) q).map (k ≪≫ ·)

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
