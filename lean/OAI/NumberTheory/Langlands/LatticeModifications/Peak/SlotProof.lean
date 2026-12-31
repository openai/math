module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.SlotCash
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.SlotFare
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.CarryLaw.Carry
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CashAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Legacy.Link.SlotRelief
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Invoice.Eligible.InvoiceProof

/-!
# Payment on an asked slot
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open DG Supply PIT Wall Lab _root_.CategoryTheory

variable {r : Wall.Roster} {I : Type} {S : Wall.Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {o : v.Bids} {i : v.Ramp x} {h : v.Linked i o}

private theorem supports [Test.CarryLaw]
    {I : Type} {B : Machine I} {D D' : Type} [AddCommGroup D] [AddCommGroup D']
    {R : Turret} {l : Legacy R B D D'}
    {ι ι' : Type} {e : Edict B D ι} {E : Edict (R.machine B) D' ι'}
    {h : l.Link e E} {w} {F} (o : h.Over w F) (b : e.Bends) (c : E.Bends)
    {d} (r : E.program.test.Rich d) {z} (hz : e.head.eff z) {z'} (k : l.yaw z = z') (C : DGCat.{0}) :
    ((E.relief z').mark C).Backs ((e.relief z).mark C) (F.pre C).h := by
  subst z'
  obtain ⟨p,t⟩ := o.gen
  have a : (show e.program.test.Packet ⥤ E.program.test.Packet from p.act).Additive :=
    inferInstanceAs p.act.Additive
  exact Test.CarryLaw.pre _ _ r F p.act t (p.relief b c hz) C

-- Work with a common pair of ambient categories as literal parameters,
-- so as not to repeatedly compare the large mark structures at definitionally
-- equal category arguments.
private theorem sp {σ τ : Type} {L : Lab σ} {N : Lab τ}
    {d : Direction L} {e : Direction N}
    (g : d.desk.Hom e.desk)
    {A B : DGCat.{0}} [Stable A] [Stable B]
    (P : d.cone.Chart A.triCat) (Q : e.cone.Chart B.triCat)
    (a : d.desk.E → Collapse.Mark A) (b : e.desk.E → Collapse.Mark B)
    (F : Strict B A)
    (h : ∀ w, (b (g.depth w)).Backs (a w) F.h)
    {w X} (t : (⟨⟨B,Q⟩,b⟩ : Till e).sp (g.depth w) X) :
    (⟨⟨A,P⟩,a⟩ : Till d).sp w (F.obj X) := by
  obtain ⟨n,pos,t⟩ := t
  rw [← map_nsmul] at t
  exact ⟨n,pos,(h _).zero t⟩

open Counter.Covenant in
private theorem cash_sp {σ τ : Type} [Finite σ] [Finite τ]
    (P : Counter S σ) (Q : Counter S τ)
    (g : P.desk.Hom Q.desk)
    (T : Test P.ι) (U : Test Q.ι) (M : Metal)
    (p : P.E → T.Push) (q : Q.E → U.Push)
    (f : T.Feasible M.C) (j : U.Feasible M.C)
    (F : Strict (U.Rep M.C) (T.Rep M.C))
    (b : ∀ w, ((q (g.depth w)).mark M.C).Backs ((p w).mark M.C) F.h) :
    ∀ {w X}, (cash Q U q M.price j).sp (g.depth w) X →
      (cash P T p M.price f).sp w (F.obj X) := by
  intro w X t
  exact sp (d := P.dir) (e := Q.dir) (A := T.Rep M.C) (B := U.Rep M.C) (X := X) (w := w) g
    ⟨(T.venue M.price f).P.price, (T.venue M.price f).P.χ⟩
    ⟨(U.venue M.price j).P.price, (U.venue M.price j).P.χ⟩
    (fun w => (p w).mark M.C) (fun w => (q w).mark M.C) F b t

namespace Asked

variable [Test.CarryLaw] [ReliefAPI]
  {sat a b : ℚ} {w : (v.edict o).Packet} {F : Enh x.test.T (v.test o).T}
  {d D : ℕ} {M : Metal}
  (s : Asked h (v.target y sat) a b w F)
  (g : v.m.IsRamp i.map)
include s g

local notation "φ" => g.good.deskHom g.mount.healthy

theorem support (p : x.Funded d) (q : v.Funded o D)
    {f : x.test.Feasible M.C} {j : (v.test o).Feasible M.C}
    {z} {Y} (e : (v.till o M j).sp ((φ).depth z) Y) :
    (x.till M f).sp z ((F.pre M.C).obj Y) := by
  exact cash_sp x.P v.m.Q φ x.test (v.test o) M
    (fun d => x.edict.relief (x.P.bill d))
    (fun d => (v.edict o).relief (v.m.bill v.U d))
    f j (F.pre M.C)
    (fun w => supports (z' := v.m.bill v.U ((φ).depth w)) s.over
      (ReliefAPI.bends p.bond.basic) (ReliefAPI.bends q.bond.basic) q.rich
      (p.bond.accord.eff w) (g.convert_bill v.U w) M.C) e

variable [Test.TariffLaw] [Test.OperatorLaw] [Probe.PricingAPI] [Test.RFLaw]

theorem slot (p : x.Lit d) (q : v.Lit o D)
    (hx : (orthant x.F).Pos (qr x.H))
    {l : Invoice x.P.dir} (e : l.Eligible)
    (c : M.price.Complete) (f j) :
    Facade.Slot (v.stall o M j) y (x.branch l) l φ sat a b F f where
  middle := by
    have t := s.passage g
    have z := x.test.cone.tube_subset_ctube x.test.cone.base_mem
    exact ⟨_,x.test.cone.base_mem,_,t.safe.maps_closed z,
      t.fare (j := j) p.rich q.rich c z⟩
  fare z hz X := by
    have t : z • rc (qr x.H) ∈ (orthant x.F).ctube :=
      orthant_ctube.mpr fun i => by
        change 0 ≤ (z * ((qr x.H i):ℂ)).im
        simpa using mul_nonneg hz.le (hx i).le
    rw [← Arena.Ramp.hor g]
    exact (s.passage g).fare (j := j) p.rich q.rich c
      (g.source.valid.safe.maps_closed t) X
  pay X := by
    refine e.pay_pull (p.valid c f).register (q.good c j).valid φ
      (F.pre M.C).obj _ (fun _ _ _ h => by
        obtain ⟨_,_,t⟩ := h
        exact ⟨_,_,(F.pre M.C).exact t⟩)
      (fun _ _ h => s.support g p.toFunded q.toFunded (j := j) h) ?_ X
    intro Y
    have u := (s.passage g).euler_pull p.rich q.rich c Y
    rw [Arena.Ramp.pull] at u
    exact u

end Asked
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
