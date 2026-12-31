module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dust
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar

/-!
# Local intertwining in the hedge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter
open scoped Ac

namespace Bench

variable (B : Bench) (ν : B.S.Move)

structure Gauge (d : B.S.Region) where
  u (X : B.N) : IsoA (B.F X) (B.F X)
  supports X : B.s.Supports (d ⊔ B.S.act ν d) (u X).hom
  twist (X Y Z : B.N) (f : B.Arr X (Y ⊗ₒ Z)) : B.s.Supports d f →
    f ≫ₐ B.A.wr (u Y).hom Z = (u X).hom ≫ₐ B.s.move ν f

def Gauges : Prop := ∀ d, B.S.Tiny d → Nonempty (B.Gauge ν d)

variable {B ν}
variable {D : Type} [AddCommGroup D] {R : Graded B.N D} {X Y : Atom B.N D}

theorem Gauge.loop {d} (g : B.Gauge ν d)
    (f : Ent R B.A X Y) (h : B.s.Supports d f.arr) :
    f.seq (Ent.ofEq _ _ rfl (g.u _).hom : Ent R B.A Y Y) =
      (Ent.ofEq _ _ rfl (g.u _).hom : Ent R B.A X X).seq
        (.mk (B.s.move ν f.arr)) := by
  apply Car.ext
  unfold Ent.seq Ent.ofEq
  rw [Car.thenTo_regrade, Car.regrade_thenTo, Car.arr_thenTo, Car.arr_thenTo,
    Car.act_pure, Car.arr_pure, Mor.seq_assoc, Car.eta_act]
  exact g.twist _ _ _ _ h


private theorem supports_regrade {d : B.S.Region} {k l : D} (e : k = l)
    {x y : B.N} (f : Car R B.A k x y) :
    B.s.Supports d f.arr → B.s.Supports d (f.regrade e).arr := by
  subst l
  exact id

theorem spray_support {d} (u : B.Arr X.aux X.aux) (h : B.s.Supports d u) :
    B.s.Supports d (Ent.ofEq _ _ rfl u : Ent R B.A X X).arr :=
  supports_regrade _ _ (h.seq (B.s.supports_passive _ _))

end Bench

namespace PIT.Hedge

variable {I : Type} {M : Machine I}
variable (H : Hedge M) (ν : ∀ i, (M.bench i).S.Move)

structure Spray where
  f (d : Dust M H.st.U) (a) : H.Arrow a a
  b (d : Dust M H.st.U) (a) : H.Arrow a a
  fb d a : (f d a).shoot.seq (b d a).shoot = .id M a
  bf d a : (b d a).shoot.seq (f d a).shoot = .id M a
  twist {a b} (x : H.Arrow a b) :
    ∀ᶠ d in atTop, (x.shoot.seq (f d b).shoot).Same H.st.U
      ((f d a).shoot.seq (x.shoot.twirl ν))

private theorem legal (free : H.guard = .any _) (a : Grain M.N)
    (u : ∀ i, (M.bench i).Arr (a.aux i) (a.aux i))
    (h : ∀ᶠ i in H.st.U.f, (M.bench i).s.Supports (H.region i) (u i)) :
    H.Legal (Shoot.fromWire M a a rfl u) :=
  ⟨.of_forall fun _ => le_rfl, h.mono fun i =>
    Bench.spray_support (R := M.R i) (X := a.atom i) (u i), by
    rw [free]
    exact .of_forall fun _ => trivial⟩


set_option backward.isDefEq.respectTransparency.types false in
theorem spray (free : H.guard = .any _)
    (move : ∀ᶠ i in H.st.U.f, (M.bench i).S.act (ν i) (H.region i) ≤ H.region i)
    (g : ∀ i, (M.bench i).Gauges (ν i)) :
    Nonempty (H.Spray ν) := by
  let w (d : Dust M H.st.U) (i : I) :=
    (g i (d.box i ⊓ H.region i) ((d.tiny i).mono inf_le_left)).some
  let u d (a : Grain M.N) i := (w d i).u (a.aux i)
  have s d a : ∀ᶠ i in H.st.U.f, (M.bench i).s.Supports (H.region i) (u d a i).hom :=
    move.mono fun i m => ((w d i).supports _).mono (sup_le inf_le_right
      (((M.bench i).S.act_mono _ inf_le_right).trans m))
  refine ⟨⟨(fun d a => ⟨_, legal H free a _ (s d a)⟩),
    (fun d a => ⟨_, legal H free a (fun i => (u d a i).inv)
      ((s d a).mono fun _ h => h.inv)⟩), ?_, ?_, ?_⟩⟩
  · intro d a; funext i
    dsimp [Shoot.seq, Shoot.val, Shoot.fromWire]
    rw [Ent.ofEq_seq, IsoA.hom_inv]
    rfl
  · intro d a; funext i
    dsimp [Shoot.seq, Shoot.val, Shoot.fromWire]
    rw [Ent.ofEq_seq, IsoA.inv_hom]
    rfl
  · intro a b x
    refine (Dust.covers x.shoot _).mono fun d p => ?_
    exact (p.and x.legal.supports).mono fun i h =>
      (w d i).loop (x.shoot.val i) (h.1.inf h.2)

end PIT.Hedge
end OAI.NumberTheory.Langlands.LatticeModifications
