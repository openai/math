module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pump
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Day

/-!
# Pump cost comparisons

Spigot radius is controlled by a single actual fee for a broad well. This is
the linear argument on one model; uniform availability comes later.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}

namespace Farm.Day

/-- A zero of an effective real price at a touch centered at `p` implies local
weakness. -/
lemma weakAt_touch_zero {O : Layer S} {M : Farm O} {k} (h : M.Day k)
    {v : M.param.Touch} {p} (hv : v.center = ptMap M.spIncl p)
    {d} (hd : VDivR.Effective d) (hz : v.eval d = 0) :
    M.cl d ∈ M.special.gd.weakAt p := by
  induction hd with
  | eff i =>
    exact h.weakAt i (by rw [h.mem_supp_iff hv i,hz]; exact lt_irrefl _)
  | add i j a b =>
    rw [map_add,add_eq_zero_iff_of_nonneg (v.eval_nonneg i) (v.eval_nonneg j)] at hz
    rw [map_add]
    exact add_mem (a hz.1) (b hz.2)
  | smul i r a =>
    rw [map_smul,smul_eq_mul,mul_eq_zero] at hz
    rw [map_smul]
    rcases hz with hz|hz
    · rw [hz, zero_smul]
      exact zero_mem _
    exact (M.special.gd.weakAt p).smul_mem r (a hz)

end Farm.Day

namespace Ordnance
variable {X : A.Rig}

lemma Armed.day_pump (h : A.Armed) (X : A.Rig) : X.farm.Day S.dim :=
  h.policy.day _

namespace Rig
variable {b : Badge S R.home} {d : VDivR X.farm.param} {r : ℝ}

set_option backward.isDefEq.respectTransparency.types false in
open _root_.CategoryTheory in
lemma mem_arbor_spIncl (X : A.Rig) (p) :
    ptMap X.farm.spIncl p ∈ X.arbor b ↔ p ∈ X.arborSp b := by
  have e : X.farm.special.base = (X.farm.spIncl ≫ X.M.map) ≫ X.O.base := by
    ext _ x : 2
    exact congrArg (X.O.base.app) x.property.symm
  simp only [arbor, arborSp, Set.mem_preimage, e, ptMap_comp]

lemma Drip.support (h : X.Drip b d) (ha : A.Armed) (eff : VDivR.Eff d) :
    X.farm.supp d ⊆ X.arborSp b := by
  intro p hp
  obtain ⟨v,hv⟩ := (ha.day_pump X).center p
  rw [(ha.day_pump X).mem_supp_iff hv eff] at hp
  rw [← X.mem_arbor_spIncl,← hv]
  exact by_contra fun n => hp.ne' (h.vanish v n)

/-- Cashability at rate r. -/
def Apertured (X : A.Rig) (d : VDivR X.farm.param) (r : ℝ) : Prop :=
  X.farm.hrz S.principal - r • X.farm.cl d ∈ X.farm.special.gd.weak

/-- No cash at this badge. -/
def DryWidth (X : A.Rig) (b : Badge S R.home) : Prop :=
  ∀ i : X.farm.special.gd.Bill, i.pt ∈ X.arborSp b → i.eval (X.farm.hrz S.principal) = 0

lemma Apertured.nonneg (h : X.Apertured d r) (hr : 0 < r)
    (i : X.farm.special.gd.Bill) (hi : i.eval (X.farm.hrz S.principal) = 0) :
    0 ≤ i.eval (- X.farm.cl d) := by
  have e := h i
  rw [map_sub,hi,zero_sub,map_smul,← smul_neg,smul_eq_mul,mul_nonneg_iff_of_pos_left hr] at e
  rwa [map_neg]

lemma Apertured.drip (h : X.Apertured d r) (hr : 0 < r) (hz : X.DryWidth b)
    (hv : ∀ v : X.farm.param.Touch, v.center ∉ X.arbor b → v.eval d = 0) :
    X.Drip b d :=
  ⟨fun _ hp i hi => h.nonneg hr i (hz i (hi.symm ▸ hp)), hv⟩

/-- Reflection property. -/
def Raindrops (X : A.Rig) (b : Badge S R.home) : Prop :=
  ∀ {F} {C : Scene S F} {t}, A.Active C t →
    ∀ (v : X.farm.param.Touch), v.center ∈ X.arbor b →
      (fun d => A.depth * v.eval d) ∈
        closure { f | ∃ (x : C.Strings), ∃ i, f = ⇑(X.M.read X.r t x i) }

lemma Raindrops.nonneg (h : X.Raindrops b)
    {F} {C : Scene S F} {t} (act : A.Active C t)
    (bd : ∀ (x : C.Strings) i, 0 ≤ X.M.read X.r t x i d)
    {v : X.farm.param.Touch} (hv : v.center ∈ X.arbor b) :
    0 ≤ v.eval d := by
  rw [← mul_nonneg_iff_of_pos_left A.positive]
  exact closure_minimal
    (t := { f : VDivR X.farm.param → ℝ | 0 ≤ f d })
    (by rintro _ ⟨x,i,rfl⟩; exact bd x i)
    (isClosed_le continuous_const (continuous_apply d)) (h act v hv)

/-- Cost comparison. It suffices that the priced reference dominates
the reservoir *after activation*. -/
lemma Raindrops.spigot_sub {r' : ℝ} (h : X.Raindrops b) (ha : A.Armed)
    (key : ∀ {F} {C : Scene S F} {t}, A.Active C t →
      ∃ d : VDivR X.farm.param, X.Apertured d r ∧
        (∀ v : X.farm.param.Touch, v.center ∉ X.arbor b → v.eval d = 0) ∧
        ∀ (x : C.Strings) i,
          r' * (A.reservoirBasin b.coast).stoneHeight x i ≤ r * X.M.read X.r t x i d) :
    X.Spigot b r' := by
  refine ⟨h, ?_⟩
  intro F C t act d hd bd
  obtain ⟨e,ap,hv,rd⟩ := key act
  have eva (v : X.farm.param.Touch) (n : v.center ∉ X.arbor b) : v.eval (r • e - d) = 0 := by
    rw [map_sub,map_smul,hv v n,hd.vanish v n,smul_zero,sub_zero]
  have day := ha.day_pump X
  have eff : VDivR.Effective (r • e - d) := by
    obtain ⟨rows⟩ := day.rows
    apply rows.effective
    intro j
    by_cases n : (rows.row j).center ∈ X.arbor b
    · apply h.nonneg act _ n
      intro x i
      rw [map_sub,map_smul,smul_eq_mul]
      exact sub_nonneg.mpr ((bd x i).trans (rd x i))
    exact (eva _ n).ge
  rw [GD.mem_weak_iff]
  intro p
  by_cases m : p ∈ X.arborSp b
  · rw [sub_eq_add_neg]
    exact add_mem (GD.mem_weak_iff.mp (ha.width _ S.valid_principal) p) (hd.weak p m)
  obtain ⟨v,hp⟩ := day.center p
  have g := add_mem (GD.mem_weak_iff.mp ap p)
    (day.weakAt_touch_zero hp eff (eva v (by rwa [hp,X.mem_arbor_spIncl])))
  rwa [map_sub,map_smul,← add_sub_assoc,sub_add_cancel] at g

lemma Raindrops.spigot (h : X.Raindrops b) (ha : A.Armed)
    (key : ∀ {F} {C : Scene S F} {t}, A.Active C t →
      ∃ d : VDivR X.farm.param, X.Apertured d r ∧
        (∀ v : X.farm.param.Touch, v.center ∉ X.arbor b → v.eval d = 0) ∧
        ∀ (x : C.Strings) i,
          X.M.read X.r t x i d = (A.reservoirBasin b.coast).stoneHeight x i) :
    X.Spigot b r := by
  refine h.spigot_sub (r := r) ha fun act => ?_
  obtain ⟨d,a,b,c⟩ := key act
  exact ⟨d,a,b,fun x i => by rw [c]⟩

end Rig
end Ordnance

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
