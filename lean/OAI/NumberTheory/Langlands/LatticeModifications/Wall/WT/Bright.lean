module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Through
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.LitCity.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Seal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Legible
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Fork

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT

open Topology.Langlands

open AG Mint Lamp Ordnance Filter Setting Lab Plaques

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {σ τ α β : Type} [Finite σ] [Finite τ]
  {d : Dial S σ} {D : Dial S τ}
  {a b : ℕ} {q r : Eon} {i : R.I} {j : ℕ}

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [CarryAPI R.toGround]
variable [ReelBase R] [Subsingleton R.I] [HomeAPI R]
  [Finite α] [Finite β]
variable [R.Valid] [ReelWarm R] [MarketAPI.{1} R] [CrownAPI S]
  (a0 : A.WTReady) (d0 : d.Valid)
include a0 d0

lemma home_mixes {h : q.Valid S a} (le : A.floor ≤ q.l)
    {ξ η ζ : (h.node i α).E} (z : ℚ)
    (e : EO.part j ξ = EO.part j η + z • EO.part j ζ) :
    (homePost A d h i α).Mixes (A.alcove d) j ξ η ζ z := by
  obtain ⟨l,bl,hi⟩ := (S.eventually_bright.and (eventually_ge_atTop A.floor)).exists
  obtain ⟨r,qr⟩ := Years.exists_ge (S := S) (a := a) (l := l) q
  have k := r.2.1
  obtain ⟨w,-,v⟩ := HomeAPI.city a0.body d0 i a hi bl α
  have m := City.market (homeCity A d i a l α) (ReelWarm.shape i a bl α)
  let f := h.step k qr i α
  have mx : (homePost A d k i α).Mixes (A.alcove d) j (f.pull ξ) (f.pull η) (f.pull ζ) z :=
    v.mixes (a := r) a0.portrait m z (by
      rw [← f.pull_part, ← f.pull_part, ← f.pull_part, e, map_add, map_smul])
  rintro x ox c e1 e2 e3
  have rk := hi.trans r.2.2
  have lo : IsCO (R.keystone q.t) := (HomeAPI.post a0.body d0 h le i α).co
  have val := HomeAPI.post a0.body d0 k rk i α
  have top : IsCO (R.keystone r.val.t) := val.co
  have col := a0.portrait _ top _ lo.isCompact
    (fun _ p _ => R.pitch_compact_coord lo.isCompact p _)
  obtain ⟨y,oy,t⟩ := Dye.Ok.child ox lo (keystone_anti R qr.1) col
  have g (Y : (h.node i α).E) (s : (homePost A d h i α).Recipe j Y c) :
      (homePost A d k i α).Loaded j (f.pull Y) y (.refl A σ) (s.leaf x) :=
    down_ships a0.body d0 d0 (takes_itself d) rk qr rfl ox oy t s
  exact mx.mix val.soon (g _ e1) (g _ e2) (g _ e3)

variable [ReelLegend R] [ReelLegible R]

lemma charge_valid {x : S.Scroll i a} {e w}
    (v : (charged R).sign A d i j e x w) : w.Valid (A.alcove d) := by
  obtain ⟨⟨q,h,le⟩,_,r,rfl⟩ := v
  let xi := h.legend i e x
  have sm (c : Bool → Option Unit) := fold_ships (j := j) a0.body d0 le xi c
  refine Post.issues_valid a0.portrait (HomeAPI.post a0.body d0 h le i Unit)
    (HomeAPI.post a0.body d0 h le i Bool).soon
    rfl rfl (sm Dye.all) (sm _) (sm _) ?_ r
  have ee := h.recolor_mix i (c := Dye.all) (d := Dye.side false) (e := Dye.side true)
    rfl rfl rfl rfl xi
  rw [← Rat.cast_one (α := ℂ)]
  exact home_mixes a0 d0 le 1 (by rw [ee, map_add, one_smul])

omit [R.Valid] in
lemma charge_supply (x : S.Scroll i a) {e} :
    ∃ w, (charged R).sign A d i j e x w ∧ w.Issued j := by
  obtain ⟨l,bl,hi⟩ := (S.eventually_bright.and (eventually_ge_atTop A.floor)).exists
  obtain ⟨w,g,v⟩ := HomeAPI.city a0.body d0 i a hi bl Unit
  have m := City.market (homeCity A d i a l Unit) (ReelWarm.shape i a bl Unit)
  obtain ⟨y⟩ := (inferInstance : Nonempty (Years S a l))
  have step {p q : Years S a l} (h : p ≤ q) :=
    p.2.1.legend_step q.2.1 h i e x
  obtain ⟨q,-,c,t,k⟩ := m.issue g j (fun q => q.2.1.legend i e x)
    (fun p q h => by rw [← Node.Map.Strict.pull_eq]; exact step h) y
  let r : (homePost A d q.2.1 i Unit).Recipe j (q.2.1.legend i e x) c :=
    ⟨(v.post q).healthy c,t,k⟩
  exact ⟨r.offer,⟨⟨_,q.2.1,hi.trans q.2.2⟩,c,r,rfl⟩,r.issued⟩

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
