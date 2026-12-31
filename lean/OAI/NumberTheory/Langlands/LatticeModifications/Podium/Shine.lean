module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Brilliance

/-!
# Paid yaws on earlier gates

Like `XP.Brilliance`, using dial parameters: strike batch n,
station gate n+2. The pledge is made only on smaller apertures;
the stretching certificate covers even the endpoint.

For horizontal Era point tests in the Gal squeeze argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Podium

open scoped Ac
open Supply PIT Emission Filter
open scoped Topology

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}

@[instance_reducible]
def stand (n : ℕ) (m : S.Records) (U : UFrame I) (F : Face) : Station I :=
  { m.station U F with batch := n+2, starts := fun i => (m.kit i).Struck F n }

structure Shine (n : ℕ) (t : XP.Narrow x) (U : UFrame I) (F : Face) (a : ℚ)
    (m : S.Records) (d : ℕ) (fare : Qty → ℚ → ℝ) : Prop where
  pos : 0 < a
  unary : ∃ r, F.slots = {r}
  aboard : Aboard (stand n m U F) (x.lamp m)
  pledge {c} : 0 < c → c < a →
    XP.Pledge (stand n m U F) n (t.punch m) d c (t.duo F c m)
  fee {w y A r} : XP.Live F a w y → OrdMark (stand n m U F) w A r →
    Tendsto (plateQuote (stand n m U F) ⊤ (XP.brow t m y) A r) U.f (𝓝 (fare w y))

  cont w : Continuous (fare w)
  anti {w y z} : XP.Live F a w y → XP.Live F a w z → y ≤ z →
    OrdLE (stand n m U F) w (XP.brow t m z) (XP.brow t m y)
  stretch : (t.duo F a m).Stretch (stand n m U F)

variable {t : XP.Narrow x} {U : UFrame I} {F : Face} {a : ℚ}
  {m : S.Records} {d : ℕ} {fare : Qty → ℚ → ℝ} {b : ℚ}

theorem Shine.brilliance (s : Shine 3 t U F a m d fare) (p : 0 < b) (q : b < a) :
    XP.Brilliance t U F b m d fare := by
  have grow {w y} (u : XP.Live F b w y) : XP.Live F a w y :=
    ⟨u.white, u.nonneg, u.le.trans (mul_le_mul_of_nonneg_right q.le
      (Finset.sum_nonneg fun i _ => u.white.nonneg i))⟩
  refine ⟨⟨p, s.unary, s.pledge p q, ?_⟩, fun l => s.fee (grow l)⟩
  intro w y u w' white le
  change XP.Live F b w y at u
  refine ⟨⟨white, u.nonneg, u.le.trans ?_⟩, (s.stretch w y (grow u) w' white le).2⟩
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => le i) p.le

end OAI.NumberTheory.Langlands.LatticeModifications.Podium
