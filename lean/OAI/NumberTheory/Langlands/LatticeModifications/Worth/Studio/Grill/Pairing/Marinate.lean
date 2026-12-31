module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Studio.Grill

/-! # Singer pair -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Filter _root_.Topology Set PIT Custodian Supply Wall Pillar

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {pr : Nat.Primes} {l : S.Scope pr} {y : ℕ → S.QuakeShape} {s : Spire l}
  {u : EaglePath s} {Ω : Mask S}
  {K : LabelKit} {R : RateAtlas K}
  {I : Type} {M : Machine I} {lm : Lamps M} {h : Holders lm} {b : Books h.gears}
  {H : Fleet R pr} {t : Terrain l y}

namespace Studio
variable [Vent]
  {σ : Summit u Ω} {k : Crown u.D}
  {P : Parade H t b} {r : PIT.Station I} {D : Deck r.U}
  {paint : Paint S r} {z : Booklet h b s.Pair}
  (st : Studio σ k P r D paint z)

namespace Grill

open Summit
variable {st} {i : I} (g : Grill st i)

open Campaign Sampling
attribute [local instance] Airspace.imprintAction Airspace.duoAction Airspace.doubledAction

variable [Roofs]

namespace Pairing
variable {g} {B : Badges} {fee : s.Pair → ℝ} {ap : ℝ}
    (p : g.Pairing B fee ap)

abbrev label := u.air.sticker (σ.hall g.m) g.n p.j p.d
abbrev price := u.air.post (σ.hall g.m) g.n p.j p.d
abbrev desk := st.office p.y

lemma toll [VentLaw] (δ : ℝ) (hδ : 0 < δ) :
    (p.desk.wharf Ω (Ω ⊓ g.a)).TollLaw
      (g.desk.port g.n (Ω ⊓ g.a)) p.price 0 (ap + δ) := by
  have cover : σ.Covers g.m g.G (paint (r.here B.width,p.j)) p.d (ap + δ) := by
    unfold Covers
    rw [add_smul, add_sub_right_comm]
    let cone := (σ.hall g.m).M.special.gd.weak
    exact cone.add_mem p.pay (cone.smul_mem hδ.le g.weak)
  exact (st.asks p.y p.high cover).toll p.desk (add_pos p.pos hδ)

lemma capped : Capped p.price := p.high.radiant.capped

lemma lc (x) : IsLocallyConstant fun z => p.label z x :=
  p.high.radiant.stationary.lc _ _ _

lemma plateau : ∃ c, p.label.Plateau u.air.scene.duo.ball c :=
  let ⟨_,h⟩ := p.high.radiant.stationary.level
  ⟨_,h _ _ _ le_rfl⟩

lemma high_bid :
    st.pic g.day B (fee + g.w • g.act) =
      p.desk.bid (σ.hall g.m) g.n (Ω ⊓ g.a) p.j p.d := by
  rw [p.match_fee, st.photo _ p.y]
  exact (st.bid p.y p.high _).symm

include p in
lemma regular :
    let x := st.pic g.day B (fee + g.w • g.act)
    Tendsto (fun ε => gap x (lower ε x)) (𝓝[>] 0) (𝓝 0) := by
  rw [st.photo _ p.y]
  have tail := p.y.tail p.room
  have lim : Tendsto (fun ε => ε * t.sched.harvest B) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
      Tendsto id (𝓝[>] 0) (𝓝 (0:ℝ))).mul_const (t.sched.harvest B)
  refine squeeze_zero' (.of_forall fun _ => gap_nonneg ..) ?_ lim
  filter_upwards [self_mem_nhdsWithin] with ε h
  exact (tail.le le_rfl bot_le).gap_le (le_of_lt h) le_rfl

variable {c : l.Imprint Ω} (hc : c.g () ∈ Ω ⊓ g.a)
    {x : s.Pair} (L : c.left () = x.1.label) (R' : c.right () = x.2.label)

include hc L R'

lemma posted :
    p.price c (u.air.pair x) = fee x + g.w * g.act x :=
  (p.high.radiant.toCard.reading_mark p.high.inks p.j L R' hc).trans
    (congrFun p.match_fee.symm x)

lemma acts (h : 0 < p.price c (u.air.pair x)) : g.act x = 1 := by
  rw [price,p.high.radiant.toCard.reading_mark p.high.inks p.j L R' hc, Airspace.reading] at h
  split at h
  · rename_i hx
    exact ite_eq_left hx
  exact absurd h (lt_irrefl 0)

end Pairing
end Grill
end Studio
end OAI.NumberTheory.Langlands.LatticeModifications.Worth
