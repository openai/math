module
public import OAI.NumberTheory.ShaFiniteness.FS.Tilt
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Dense

/-!
# Rate additivity via bifurcating bars
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits Stage Stage.Obj Tower WC WC.Bundle Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} {W : WC D.wt} [W.Sound] {s t : Stamp}

namespace Board

variable (P : Board D W s) (Q : Board D W t) (u : FinPlace D.K)

variable {P Q u}

theorem rate_pair {r : Stamp} {R : Board D W r}
    {f : P.obj ⟶ₒ Q.obj} {g : P.obj ⟶ₒ R.obj}
    {F G}
    {X : P.obj.Cut} {Y : Q.obj.Cut} {Z : R.obj.Cut}
    (kf : P.Inter Q f) (kg : P.Inter R g)
    (hf : (P.can 0).Spec (Q.can 0) f u F)
    (hg : (P.can 0).Spec (R.can 0) g u G)
    (surj : ∀ y ∈ Q.base u, ∀ z ∈ R.base u, ∃ x ∈ P.base u, F x = y ∧ G x = z)
    (vol : P.obj.vol = Q.obj.vol + R.obj.vol)
    (mn : f.map X ≤ Y) (mo : g.map X ≤ Z)
    (mass : len X = len Y + len Z)
    (x : P.Stable X) (y : Q.Stable Y) (z : R.Stable Z) :
    P.rate u X = Q.rate u Y + R.rate u Z := by
  refine (P.flow u).response_pair (P.stable_red u x) (Q.stable_red u y) (R.stable_red u z)
    (P.pow_pos u zero_le_one) (Q.pow_pos u zero_le_one) (R.pow_pos u zero_le_one)
    hf.sends hg.sends (hf.sync.carries mn) (hg.sync.carries mo)
    (kf.hot_comm hf.sync 1) (kg.hot_comm hg.sync 1) ?_ (by simpa)
  have h : (F.prod G).Onto (P.base u) ((Q.base u).prod (R.base u)) := by
    constructor
    · exact fun _ a => Lat.mem_prod.mpr ⟨hf.sends a,hg.sends a⟩
    · rintro ⟨_,_⟩ k
      obtain ⟨i,j⟩ := Lat.mem_prod.mp k
      obtain ⟨a,ha,p,q⟩ := surj _ i _ j
      exact ⟨a,ha,Prod.ext p q⟩
  have b : (P.loc u).rank = (Q.loc u ×ₜ R.loc u).rank := by
    calc
      _ = P.obj.vol := (P.can 0).rank_loc u
      _ = (Q.obj ×ₒ R.obj).vol := by rw [vol_prod,vol]
      _ = _ := (((Q.can 0).prod (R.can 0)).rank_loc u).symm
  obtain ⟨e,l,k⟩ := h.iso b
  intro d _ a _ i j
  rw [← e.apply_mem_lat,e.lat_down,k,← e.hom_apply,l]
  obtain ⟨b,i,eb⟩ := Lat.mem_down.mp i
  obtain ⟨c,j,ec⟩ := Lat.mem_down.mp j
  exact Lat.mem_down.mpr ⟨(b,c), Lat.mem_prod.mpr ⟨i,j⟩, Prod.ext eb ec⟩

end OAI.NumberTheory.ShaFiniteness.Board
