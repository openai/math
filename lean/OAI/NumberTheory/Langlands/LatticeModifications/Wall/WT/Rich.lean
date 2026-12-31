module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Fund
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Cash.CashVoucher
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Seal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Home
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dial.Dial

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

/-!
# Uniform charge control from chamber soundness

Same-cell currency change in a principal-width recipe gives issuance
with uniform costs. That this computes the weight charge uses
soundness in the target chamber; we need no compatibility of stamps across
the (potentially irrational) currency change.
-/
namespace WT

open Lamp

open AG AG.Space Lab Ordnance Plaques

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    [ChowBM R.k] [Biv (Space R.k)]
    {p : WT.Almanac R} {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}

variable [ChowCharge R.k] [ReelBase R] {M : ℝ}

abbrev silverDial (S : Shape R) := Dial.onePrice S.principal

lemma rich_recipe
    (b : A.Body) {a} {q : Eon} (h : q.Valid S a)
    {α : Type} [Finite α] {ξ X}
    (r : (homePost A (silverDial S) h i α).Recipe j ξ X)
    {t s} (hs : ((homePost A (silverDial S) h i α).q X).dir.Cheap r.script t s
      (((homePost A (silverDial S) h i α).q X).dir.old.vec 1))
    {σ : Type} [Finite σ] (d : Dial S σ) (hd : d.Valid) (rich : d.Riches M) :
    ∃ R : (homePost A d h i α).Recipe j ξ X,
      ((homePost A d h i α).q X).dir.Cheap R.script t ((max M 1)⁻¹ * s)
        (((homePost A d h i α).q X).dir.old.vec 1) := by
  let P := (homePost A (silverDial S) h i α).q X
  let Q := (homePost A d h i α).q X
  obtain ⟨y,e,size⟩ := rich
  have eq : Q.L y = P.L 1 := by
    change P.M.special.hrz (d.width y) = P.M.special.hrz ((1 : ℝ) • S.principal)
    rw [e,one_smul]
  have g : Q.Healthy := home_healthy b hd X
  let f : P.Cash σ M := ⟨Q.L,g,r.healthy,y,size,eq⟩
  have v := f.voucher r.voucher
  have c := f.cheap hs
  exact ⟨⟨g,f.hom.script r.script,v⟩,c⟩

variable [ReelLegend R] (c : (charged R).Sound)
include c

lemma rich_fund (ok : A.WTReady) : (charged R).Fund A i j e M := by
  intro a x
  have h := (c ok).room (silverDial S) (Dial.principal_valid S) i j e
  obtain ⟨w,hw,p⟩ := h.supply x
  obtain ⟨t,s,tj,hs⟩ := p 1 (orthant_pos.mpr fun _ => zero_lt_one)
  have v := h.valid _ _ hw
  refine ⟨w.U,w.O,w.sectors.card,t,(max M 1)⁻¹ * s,v.co,v.patrol,v.coloring,
    tj,mul_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right ..))) hs.pos, ?_⟩
  intro σ _ d hd rich
  obtain ⟨q,X,r,rfl⟩ := hw
  obtain ⟨r',k⟩ := rich_recipe ok.body q.2.1 r hs d hd rich
  exact ⟨r'.offer,⟨q,X,r',rfl⟩,rfl,rfl,rfl,k⟩

variable [R.Valid] [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
    [ChowPointAPI R.k] [ProperCancel (Space R.k)]

lemma uniform :
    letI := (charged R).program
    WTUniformAPI R := by
  let := (charged R).program
  constructor
  intro S A ok i j e z T M
  exact (rich_fund c ok).bound (c ok) (.smooth _) z T

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
