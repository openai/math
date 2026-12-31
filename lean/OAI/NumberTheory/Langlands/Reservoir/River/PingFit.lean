module
public import OAI.NumberTheory.Langlands.Reservoir.River.Ping
public import OAI.NumberTheory.Langlands.Reservoir.River.Sync
public import OAI.NumberTheory.Langlands.Reservoir.River.SplashGauge
import OAI.NumberTheory.Langlands.UFrame.Temperature
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.PriceCost

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir.River
open scoped Ac
open LatticeModifications Bench Thread Filter
open ArithmeticShtukas.Sleeve _root_.CategoryTheory DG
variable {I : Type} {R : River I} {U : UFrame I}

variable {κ : Type} {L : Lab κ} {z : κ → ℂ} {V : L.Venue}
variable {s : Performance V.C (R.thread U)}
variable [U.CI] [Serre.Available.{0}] [Db.Law] [BUP.Law] {w : Width}
local notation "D'" => D U R.P w
local notation "Q" => dPrice U R.P w
local notation "j" => cmp U R.P w

lemma ping [Brew] [Wires.ExtensionKit.{0, 0}]
    (q : (R.eye U w).Watts) (t : Performance D' (R.thread U))
    (amp : q.wick.Amplifies (R.eye U w).coin t)
    (G : V.C.Obj ⥤ (D').Obj)
    (enh : ∃ g : V.C ⟶ _, Nonempty (g.h ≅ G)) (sync : Sync s t G) :
    Ping V w s G := by
  have ex : TriCat.Exact (C := V.C.triCat) (D := (D').triCat) G := by
    obtain ⟨g, ⟨i⟩⟩ := enh
    exact g.exact.of_iso i
  refine ⟨enh, ?_, ?_⟩
  · intro P c hc bd X Y k x i
    refine UFrame.cool_iff.mpr ?_
    intro d hd
    let b := R.bell U ⟨d, hd⟩
    refine ⟨_, splash_gauge R U w q t amp b.rock, ?_⟩
    have e := ((sync _ X).trans (turn_ripple t (⟨d, hd⟩) i)).cost Q
    change (Q).cost (t.ripple _ Y) ≤ _
    rw [← e, mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (x ⟨d, hd⟩) hc)
    obtain ⟨T, _, r⟩ := V.C.triCat.cone (s.ripple b.g X)
    rw [P.cost_eq r, (Q).cost_eq (ex r)]
    exact bd T
  · intro d n X Y x i
    apply hot_splash R U w q t amp ((R.bell U d).rock_chime n)
    change t.ripple _ Y = _
    rw [← Bell.power_ripple]
    exact (((sync _ X).trans (turn_ripple t d i)).pow n).zero
      (by rw [← map_power, x, ex.map_zero])

end OAI.NumberTheory.Langlands.Reservoir.River
end
end
