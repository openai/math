module

public import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch.Pour
public import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Branch.FlowReading

/-!
# Unfurling via individual model fee agreement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {I : Type}

  [Fintype I] [DecidableEq I] {g : Rise l I}
open AG WildSpring Branch

namespace Crown
variable {D D' : Diadem g}

private lemma price_buff (k : Crown D) (ho : g.Ordinary)
    (X : D.Rig) (h) (d : VDivR X.M.param) (w) :
    k.price X h w - X.farm.cl d ∈ X.farm.special.gd.weak ↔
    Buff d (g.width g.base (g.sumPair w)) := by
  unfold price
  rw [Rise.Dye.price_def,(k.valid X h).zero ho]
  rw [LinearMap.zero_apply,map_zero,add_zero]
  rfl

theorem unfurls_of_pour (hp : Pour (g.shape g.base)) (k : Crown D) (k' : Crown D')
    (ho : g.Ordinary) (hf : D.floor = D'.floor) (hd : D.stamp.Duct D'.stamp) :
    k.Unfurls k' := by
  obtain ⟨b,hb,ht,hp'⟩ := hd.factor
  have comp : Compatible b D.A.T D.A.N D'.A.T D'.A.N :=
    ⟨fun i => ht _ _,fun i => hp' _ _⟩
  intro σ w x a ha
  obtain ⟨X,H,d,rfl,wk⟩ := (k.weak w x a).mp ha.weak
  have eff : VDivR.Effective d := (k.fee_nonneg X H d).mp (ha.valid.nonneg id)
  obtain ⟨M,e,δ,hm,hl,h⟩ := hp b comp X.nice X.loose d
  let Y : D'.Rig := ⟨X.O,X.r,M,hm,hl,hf.ge.trans X.high⟩
  have K := k'.ordinary ho Y
  refine ⟨k'.fee Y K e, ⟨ha.wide, ⟨k'.fee_mem Y K e,?_⟩, ?_⟩, ?_⟩
  · intro _
    exact (k'.fee_nonneg Y K e).mpr (h.effective (k'.day Y).rows.some eff)
  · exact (k'.weak w _ _).mpr
      ⟨Y,K,e,rfl,(k'.price_buff ho Y K e _).mpr
        (h.weak ((k.price_buff ho X H d _).mp wk))⟩
  intro Q z
  exact h.measure hb D.stamp.positive D'.stamp.positive
    (k.epoch.unique D.stamp.positive X Q z)
    (k'.epoch.unique D'.stamp.positive Y Q z)

end Crown
end OAI.NumberTheory.Langlands.LatticeModifications
