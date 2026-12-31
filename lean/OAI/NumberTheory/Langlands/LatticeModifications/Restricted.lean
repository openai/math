module

public import OAI.NumberTheory.Langlands.LatticeModifications.Angle
public import OAI.NumberTheory.Langlands.LatticeModifications.TellerWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.Reprice

/-!
# Restricting to a same-face counter
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Supply Wall Lab
open scoped NNRat

variable {I : Type} {M : Machine I} {R R' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'}

namespace Wall.Counter.Map

variable {F G : Face} {C : Counter S' F} {P : Counter S G} {f : Map C P}

lemma Incl.reprices (h : f.Incl) (p : P.Healthy) :
    C.ledger.heading.Reprices f.yaw.toAddMonoidHom P.ledger.heading where
  eff := h.good.yaw_mem p
  live := h.live p

open AG

lemma Good.yaw_scalar (h : f.Good) (p : P.Healthy) :
    ∃ c : ℚ≥0, 0 < c ∧ f.yaw C.costs.scalar.val = c • P.costs.scalar.val := by
  obtain ⟨c,hc,e⟩ := h.scalar
  refine ⟨⟨c,hc.le⟩,hc,?_⟩
  change _ = c • P.costs.scalar.val
  have e' (Q : Counter S G) :
      Q.costs.cost (qr Q.costs.scalar.val) = VDivR.scalar _ :=
    Q.costs.eCost_scalar
  have : qr (f.yaw C.costs.scalar.val) = qr (c • P.costs.scalar.val) := by
    apply p.full.bijective.1
    rw [h.cost_yaw p,map_smul,map_rat_smul,e']
    change f.fee (C.costs.eCost C.costs.scalar) = _
    rw [C.costs.eCost_scalar,e]
  exact funext fun i => Rat.cast_injective (α := ℝ) (congrFun this i)

end Wall.Counter.Map

namespace Teller.Shell

variable {w : Wharf M} {C : Counter S' w.st.F} {P : Counter S w.st.F}

@[instance_reducible]
def restrict (D : Shell w P) (f : Counter.Map C P) : Shell w C where
  teller := D.teller.reprice f.yaw.toAddMonoidHom
  office := D.office.reprice f.yaw.toAddMonoidHom
  dim := D.dim

theorem Honest.restrict {D : Shell w P} {f : Counter.Map C P}
    (h : D.Honest) (l : f.Incl) (hc : C.Healthy) :
    (D.restrict f).Honest where
  healthy := hc
  one := h.one
  wharf := h.wharf
  ci := h.ci
  guard := h.guard
  aboard := h.aboard
  floor := h.floor
  credit _ _ a := by
    obtain ⟨_,f⟩ := h.credit _ _ (l.live h.healthy a)
    exact ⟨_,f.reprice⟩
  regular := h.regular.reprice (l.reprices h.healthy)
  high x b := by
    change OrdLE _ _ _ (D.office.duo.hi (f.yaw 0))
    rw [map_zero]
    exact h.high x b
  paid := Schedule.Paid.reprice (l.reprices h.healthy) h.paid
  scalar e := Sun.Pays.reprice (l.reprices h.healthy) (h.scalar e)
  separates := by
    rintro _ _ ⟨apart⟩
    apply Office.Separates.reprice (l.reprices h.healthy) _ (fun _ => ?_)
    · apply h.separates
      rename_i d
      have : (fun i => f.yaw (C.bill (d i))) =
          (fun i => P.bill (l.good.depth h.healthy (d i))) :=
        funext fun i => l.good.yaw_val h.healthy (d i)
      change P.Squares _ (fun i => f.yaw _)
      rw [this]
      exact Counter.Squares.mk ((l.good.deskHom h.healthy).apart apart)
    · rename_i d i
      exact (d i).2
  sun p pos := by
    obtain ⟨c,cp,e⟩ := l.good.yaw_scalar h.healthy
    change ∃ _, D.teller.emits (f.yaw _) _ false
    simpa only [map_nnrat_smul,e,smul_smul] using h.sun _ (mul_pos pos cp)
  kill p pos := by
    obtain ⟨c,cp,e⟩ := l.good.yaw_scalar h.healthy
    obtain ⟨n,pn,a,k⟩ := h.kill _ (mul_pos pos cp)
    refine ⟨n,pn,a,?_⟩
    change D.teller.emits (f.yaw _) _ true
    rwa [map_nsmul,map_nnrat_smul,e,smul_smul p c]

end Teller.Shell
end OAI.NumberTheory.Langlands.LatticeModifications
