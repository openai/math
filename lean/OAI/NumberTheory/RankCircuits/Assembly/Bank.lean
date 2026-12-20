/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Clutch
public import OAI.NumberTheory.RankCircuits.Assembly.Scoreboard

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096

namespace Cab
open ScaleSeq St Filter SQ Eng Collision

variable {F : Cab z} {G : Gear z.rankR} {K : ℝ}

variable {I E : Type} (L : Layout I E) {ε : ℝˢ}
local notation "ι" => z.main.G.ofReal
local notation "Q" j:max => L.board z j ε

section
variable (d : Recipe) (q : Strip)
local notation "V" => z.main.X (q.slot ε)

/-- Single strip storage receipt: tap radius and banked gain. -/
structure Bank (F : Cab z) (G : Gear z.rankR) (K : ℝ) (R : (V).Flag) : Prop where
  invite : Invite d q F none R
  wins (B : (V).Flag) (tap : Tap d q none R B) :
    Capped (ι q.buy * F.score d q G ε none R B)
      (G.charge * d.rush none + K * (q.blemish + q.buy * q.loss d) - d.edge G * q.mass)

lemma Clutch.bank_of (c : F.Clutch G ε K)
    (R : (V).Flag) (i : Invite d q F none R)
    (gain : let X := F.starting d q G ε none
            ∀ A : (V).Flag, A.Nudged R (ε * std (d.radius q none)/3) →
              Capped (ι q.buy * tally G ε X X R A)
                (G.charge * d.rush none + d.pulse none * (K * q.blemish))) :
    Bank d q F G K R := by
  refine ⟨i,fun B t => ?_⟩
  obtain ⟨A,n,g⟩ := c.tow d q R B i.1 i.2 t
  let X := F.starting d q G ε none
  have e : F.score d q G ε none R B = tally G ε X X R A + F.score d q G ε none A B := by
    unfold score tally X
    rw [← add_div, sub_add_sub_cancel]
  rw [e,mul_add]
  apply ((gain A n).add (g.scale q.buy_pos.le)).mono

  rw [Recipe.pulse,← q.hor_buy]
  have z₀ : 0 ≤ K * q.blemish := mul_nonneg ((by norm_num : (0:ℝ) ≤ 3200).trans c.big)
    q.blemish_pos.le
  have z₁ := mul_le_mul_of_nonneg_right c.fuel_bound
    (mul_pos q.buy_pos (q.loss_pos d)).le
  linear_combination 3/4*z₀ + z₁

end

theorem Clutch.bank [Soundness] [Engine] [Fintype I]
    (leg : L.Legal (airspace z)) (c : F.Clutch G ε K) (i : I × Bool) :
    ∃ R, Bank (ε:=ε) L.d (L.slot i) F G K R := by
  obtain ⟨_,_,R,a⟩ := (c.prize L (L.slot i) none leg).exists
  refine ⟨R i, c.bank_of L.d (L.slot i) _ ⟨(a.box i).fits (by trop only),a.near i⟩ ?_⟩
  intro X A n
  apply (L.single_covers c.pace G i X (R i) A).capped
  exact ((Capped.refl _).add (L.dot_cap z c.pace K c.fee none i)).down (a.single i A n)
