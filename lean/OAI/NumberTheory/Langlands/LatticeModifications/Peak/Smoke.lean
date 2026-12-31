module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Facade
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Purse
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.RF
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-!
# Tiny votive labeling and facade wick
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open DG Supply PIT Wall Lab _root_.CategoryTheory _root_.Filter Topology Facade

variable {r : Roster} {I : Type} {S : Wall.Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {o : v.Bids} {M : Metal}

namespace Arena

@[instance_reducible] def till (v : Arena S B) (o : v.Bids) (M : Metal)
    (f : (v.test o).Feasible M.C) : Till v.m.Q.dir :=
  Counter.Covenant.cash v.m.Q (v.test o) (fun d => (v.edict o).relief (v.m.bill v.U d)) M.price f

@[instance_reducible] def stall (v : Arena S B) (o : v.Bids) (M : Metal)
    (f : (v.test o).Feasible M.C) : Stall v o M :=
  ⟨(v.till o M f).home.P,(v.till o M f).sp⟩

variable (v x y) (sat L a : ℚ)

private lemma tick_add (w : ℚ) :
    v.tick x y sat L a 0 + w • v.m.Q.hor (v.m.inlet x.F x.H) = v.tick x y sat L a w := by
  have aux : v.m.Q.hor (v.m.inlet x.F x.H) =
      v.m.tag ((x.F.extendTo v.F x.H,0),0) := rfl
  rw [aux, tick, tick, ← map_smul, ← map_add]
  refine congrArg _ (Prod.ext (Prod.ext ?_ (by simp)) (by simp))
  dsimp
  rw [zero_add, add_smul, map_add, map_smul _ w]
  abel

private def lit : Stencil Unit v.m.Q.ι where
  origin := v.tick x y sat L a 0
  dir _ := v.m.Q.hor (v.m.inlet x.F x.H)

local notation "s" => lit x y v sat L a

private lemma label (w) : (s).label w = v.tick x y sat L a (w ()) := by
  have e : w = w () • Euler.axis () := by
    ext ⟨⟩
    simp [Euler.axis]
  rw [Stencil.label,e,map_smul, Stencil.mat_axis]
  simpa [lit, Euler.axis] using tick_add x y v sat L a (w ())

private lemma route (z : ℂ) :
    (s).route (fun _ => z) = z • hor v x - rc (qr (v.tick x y sat L a 0)) := by
  rw [Stencil.route_apply, show (fun _ : Unit => z) = z • Euler.axis () by
    ext ⟨⟩; simp [Euler.axis], map_smul,
    ← rc_axis, cx_rc, rx_axis, Stencil.mat_axis, hor, v.m.inlet_qr, v.m.Q.hor_qr]
  rfl

end Arena

variable [Probe.PricingAPI] [Test.RFLaw]
variable {D : ℕ} {C : DGCat.{0}}
  {q : Award x y} {sat : ℚ} {f : Hear C}
  {c : M.price.Complete} {Γ : Enh C ((v.test o).Rep M.C)}

theorem Votive.wick (g : v.Funded o D) (hx : 0 ≤ qr x.H)
    (V : Votive q sat f c Γ) (b : (v.test o).Feasible M.C) :
    Wick (v.stall o M b) q sat f Γ := by
  obtain ⟨L,d,t,st,lim⟩ := V
  refine ⟨L,fun z h X => (lim z h X).congr' ?_⟩
  filter_upwards [st] with a α
  rw [← Arena.route]
  congr 1
  let s := Arena.lit x y v sat L a
  have stage : (v.test o).Staged (t a) s := fun w => by
    rw [show s.label w = _ from Arena.label x y v sat L a w]
    exact α w
  refine stage.fare_of_dir (h:=b) g.rich ⟨_,c⟩ (w:=fun _ => z) (fun _ => h) ?_ (Γ.ob X)
  intro i
  have u := g.bond.healthy
  exact u.nn.mpr (by
    change v.m.Q.Silver (qr (v.m.Q.hor (v.m.inlet x.F x.H)))
    rw [← v.m.Q.hor_qr, ← v.m.inlet_qr]
    exact u.hor_silver (v.m.inlet_nonneg hx))

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
