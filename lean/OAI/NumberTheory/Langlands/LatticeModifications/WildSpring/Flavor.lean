module

public import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Salt
public import OAI.NumberTheory.Langlands.LatticeModifications.SpringGrowth

/-!
# Combining deep-well thresholds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {I : Type}

namespace WildSpring

open Filter AG
attribute [local instance 2000] Rise.sceneSMul

theorem brine_of [DuctAPI l]
    (deep : ∀ {g : Rise l Unit} {z : g.Tags} (s : l.field.Spring)
      {W : Well (l.setting Unit) (g.scene g.base z)},
      W.Valid → W.w = .const 1 → ∃ M : ℝ, ∀ᶠ i in atTop, ∀ D : Diadem g,
        D.A.Active (g.scene g.base z) (s.t i) →
        (∀ j (n : ℕ+), D.A.N j = some n → M < n.val * D.A.depth) →
        ∃ (X : D.A.Rig) (d : VDivR X.farm.param), RealCoeff.Rational d ∧
          ∀ x y, X.M.read X.r (s.t i) x y d = W.stoneHeight x y) :
    BrineAPI l where
  salting := by
    intro g D z c k hc hk ho hz hf w vw
    obtain ⟨s,i,hi⟩ := hf
    choose M often using fun W : w => deep s (vw W.val W.2).1 (vw W.val W.2).2
    obtain ⟨r,hr⟩ := Finite.bddAbove_range M
    obtain ⟨n,use,b,et,hb,hz',hi⟩ := ((eventually_all.mpr often).and
      (Signet.grow hz hi (r+1))).exists
    let D' : Diadem g := ⟨b,D.floor⟩
    obtain ⟨k',hk'⟩ := hc.issue D' (b.opens_of_ordinary ho) (hc.high (D:=D) hk)
    have ha : D'.A.Active (g.scene g.base z) (s.t n) :=
      et ▸ b.active _ _ _ z hz'
    refine ⟨D',hz',⟨s,n,?_⟩,rfl,hb,k',hk',k.unfurls k' ho rfl hb, ?_⟩
    · change Signet.reachesParam _ b.t _
      rw [et]
      exact reaches_self _
    intro W hW
    obtain ⟨X,d,hd,read⟩ := use ⟨W,hW⟩ D' ha (fun j m hm => by
      have h : M ⟨W,hW⟩ ≤ r := hr (Set.mem_range_self _)
      refine (h.trans_lt (lt_add_one r)).trans_le ?_
      rw [mul_comm]
      have e := hi (g.panel g.base j).1 (g.panel g.base j).2
      unfold Signet.radius at e
      change b.N (g.panel g.base j).1 (g.panel g.base j).2 = _ at hm
      rw [hm] at e
      exact WithTop.coe_le_coe.mp e)
    exact salts k' ho hz' s n et (vw W hW).1 X d hd read

end WildSpring
end OAI.NumberTheory.Langlands.LatticeModifications
