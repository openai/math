module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Festival
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Festival.FestivalClip

/-!
# Kindling at a festival

Each sufficiently late season produces a profile using a pulse for each
partition. For each fixed input, sufficiently fine partitions realize
score at most the shortfall in the nominal mass plus arbitrarily small
error. Use exactly these profiles to get vanishing outer score.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Custodian PIT Supply Peak Filter
open scoped Topology Ac

variable {I : Type} {M : Machine I} {L : Lamps M}
  {h : Holders L} {s : Station I} {A : Atlas s h}
  {Z C : Type}

namespace Festival

variable {w : Festival A Z C} {q : Call I}

open scoped ENNReal
variable [GeneralizedBooleanAlgebra C]

abbrev Profile (w : Festival A Z C) (q : Call I) :=
  (π : Finpartition w.Ω) → Reel M (w.kept π) (q.extra w.S w.T)

instance : Nonempty (Profile w q) :=
  ⟨fun _ => ⟨fun _ => tUnit _, fun _ => tUnit _, fun _ _ => 0⟩⟩

def miss (w : Festival A Z C) (r : ℚ) (n : ℕ) :=
  w.g.gross r - w.nominal n / w.mass * w.g.gross r

structure GoodAt (n : ℕ) (p : Profile w q) : Prop where
  rated (π) : (p π).Rated s.U (fun i => w.mass * s.unit (Slots.markers q.m w.T) i)
  small {F r} : w.RootOK q F r → ∀ ε, w.miss r n < ε →
    ∀ᶠ π in atBot,
      w.markScore q F n (w.kept π) (p π) ≤ ENNReal.ofReal ε

namespace License
variable (k : w.License)
include k

lemma tendsto_miss (r : ℚ) : Tendsto (w.miss r) atTop (𝓝 0) := by
  have t := tendsto_const_nhds (x := w.g.gross r) |>.sub
    ((k.nominal.div_const w.mass).mul_const (w.g.gross r))
  simpa only [div_self k.positive.ne', one_mul, sub_self] using! t

variable (σ : LongBridge.Scope w.μ w.Ω)

include σ in
lemma found [Visibility] (c : w.CallOK q) :
    ∀ᶠ n in atTop, ∃ p : Profile w q, GoodAt n p := by
  filter_upwards [k.stalls q c] with n z
  obtain ⟨pilot,u⟩ := z
  obtain ⟨p,hp⟩ := Visibility.lift k.ok.instruments.ready k.sunny _ u.valid
    w.Ω w.mass k.positive u.within
  refine ⟨fun π => reel (p π) _, fun π => rated _ _ k.ok (hp.powered π), ?_⟩
  intro F r f ε he
  have g := u.deck f
  have le : A.W * w.g.gross r - A.W * ε <
      w.nominal n / w.mass * A.W * w.g.gross r := by
    unfold miss at he
    linarith only [mul_lt_mul_of_pos_left he k.ok.instruments.pos]
  obtain ⟨δ,hδ,still⟩ := exists_between (sub_pos.mpr le)
  have strict := lt_sub_comm.mp still
  filter_upwards [hp.shines r _ _ _ _ g.ready _ hδ] with π t
  exact at_show _ (hp.powered π) k c f g σ.nonneg π
    (hp.lands r _ _ _ _ g.ready π) ε
    (lt_of_lt_of_le (Bud.bill_lt.mpr strict) t)

public theorem kindles [Visibility] : w.Kindles σ := by
  intro q c
  let p (n : ℕ) : Profile w q := Classical.epsilon (GoodAt n)
  have h : ∀ᶠ n in σ.N.f, GoodAt n (p n) :=
    ((k.found σ c).mono fun _ hp => Classical.epsilon_spec hp).filter_mono σ.late
  refine ⟨fun t => p t.1 (σ.part t.1 t.2), ?_, ?_⟩
  · exact (σ.N.eventually_prod).mpr (h.mono fun n hn =>
      .of_forall fun j => hn.rated (σ.part n j))
  · intro r hr X x fresh
    let F : Filament I := ⟨X,Slots.markers q.m w.S,r • w.H⟩
    have f : w.RootOK q F r := ⟨hr,rfl,rfl,x,fresh⟩
    apply ENNReal.tendsto_nhds_zero.mpr
    intro b hb
    obtain ⟨ε,_,he,eb⟩ := ENNReal.lt_iff_exists_real_btwn.mp hb
    apply σ.N.eventually_prod.mpr
    filter_upwards [h, ((k.tendsto_miss r).eventually_lt_const
      (ENNReal.ofReal_pos.mp he)).filter_mono σ.late] with n hn t
    exact ((σ.fine n).eventually (hn.small f ε t)).mono fun _ hk => hk.trans eb.le

end License
end Festival
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
