module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Plan
public import OAI.NumberTheory.RankCircuits.Analytic.Certificate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

namespace Plan

variable (p : Plan K)

def depth := p.fee / p.t.a
def rate := wt K * (2 * p.depth)

def parcel (j) (m : N → p.M) := p.post j ∘ m
def cue (σ : Arch K) := p.parcel (N := N) (p.owner σ)

def ticket (ι : K →+* F) (msg : α → N → p.M) : Ticket F α :=
  fun σ => Test.exact p.depth (p.cue (σ.comp ι) ∘ msg)

theorem depth_pos : 0 < p.depth :=
  div_pos p.good.fee_pos p.t.scale.freq

theorem postage_eq : p.h * p.rate = p.u * p.θ := by
  unfold h rate wt depth u θ
  have a : 0 < p.t.a := by lcash only
  field_simp

theorem parcels : Function.Bijective (fun m : N → p.M => fun j => p.parcel j m) := by
  constructor
  · intro x y e
    exact funext fun l => p.equiv.1 (funext fun j => congrFun (congrFun e j) l)
  · intro f
    choose m h using fun l => p.equiv.2 (fun j => f j l)
    exact ⟨m,funext fun j => funext fun l => congrFun (h l) j⟩


theorem addresses (f : p.J → ℝ) : ∑ σ, f (p.owner σ) = 2 * ∑ j, f j := by
  classical
  rw [←Fintype.sum_fiberwise p.owner,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f j) (fun σ _ => congrArg f σ.property),
    Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,p.pair,nsmul_eq_mul]
  norm_num

theorem refund [Laws P] (ι : K →+* F) (msg : α → N → p.M) :
    Refundable P msg (p.ticket ι msg) p.rate := by
  classical
  let pay (j i : p.J) := if i = j then p.depth else 0
  intro β y q
  refine Refundable.assemble p.parcel p.parcels.1
    (fun j σ => pay j (p.owner (σ.comp ι))) ?_ ?_ ?_ y q
  · intro j σ
    unfold pay; split
    · exact p.depth_pos.le
    · exact le_rfl
  · intro j
    refine (GScan.wt_base ι (fun σ => pay j (p.owner σ))).trans ?_
    rw [addresses]
    simp [pay,rate]
  · intro j σ
    by_cases h : p.owner (σ.comp ι) = j
    · subst j; right; simp [pay,ticket,cue]
    · exact .inl (ite_eq_right h)

variable [Fintype N]

theorem log_card : log (Nat.card (N → p.M)) = lanes N * p.size := by
  rw [Nat.card_fun,Nat.cast_pow,log_pow,Nat.card_eq_fintype_card,size]


theorem cue_cost :
    ∑ σ, Config.rangeLog (p.cue (N := N) σ) = 2 * (lanes N * p.size) := by
  let f (m : N → p.M) (j) : Set.range (p.parcel j) := ⟨_,m,rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y e
      exact p.parcels.1 (funext fun j => congrArg Subtype.val (congrFun e j))
    · intro z
      obtain ⟨m,h⟩ := p.parcels.2 (fun j => (z j).val)
      exact ⟨m,funext fun j => Subtype.ext (congrFun h j)⟩
  refine (p.addresses (fun j => Config.rangeLog (p.parcel (N := N) j))).trans ?_
  rw [←p.log_card,Nat.card_congr (Equiv.ofBijective f bij),Nat.card_pi,Nat.cast_prod,log_prod]
  · rfl
  · intro j _; exact_mod_cast Nat.card_pos.ne'

theorem postage_units [Nonempty N] : p.t.hu N * p.rate = p.t.eu K N * p.θ := by
  apply mul_right_cancel₀ (lane_pos N).ne'
  rw [mul_assoc,mul_assoc,mul_comm p.rate,mul_comm p.θ,p.hmul,p.emul,p.postage_eq]

end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
