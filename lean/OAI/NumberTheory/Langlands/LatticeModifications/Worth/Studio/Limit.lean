module

public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Desk.Neon
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Studio.Socket
import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Office.Strait

/-!
# Recover pressure from a strip test
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Filter _root_.Topology Set PIT Custodian Supply Wall Pillar

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {s : Spire l}
  {u : EaglePath s} {Ω : Mask S}
  {K : LabelKit} {R : RateAtlas K}
  {I : Type} {M : Machine I} {lm : Lamps M} {h : Holders lm} {b : Books h.gears}
  {H : Fleet R p} {t : Terrain l y}

namespace Studio
variable [Vent]
  {σ : Summit u Ω} {k : Crown u.D}
  {P : Parade H t b} {r : PIT.Station I} {D : Deck r.U}
  {paint : Paint S r} {z : Booklet h b s.Pair}
  (st : Studio σ k P r D paint z)

variable [Roofs]
  {m : σ.F.I} {n : ℕ} {j : ℝ} {d : (σ.hall m).Fees} {f : σ.O.Fee}

open Airspace Campaign
variable {a : Mask S} {L : u.air.ScopeGlass Ω}

variable {i : I} {A : Badges} (x : Passenger P r D z i A)

attribute [local instance] imprintAction duoAction doubledAction

omit [Roofs] in
lemma accepts
    (read : ReadsStrip L (Ω ⊓ a) (u.air.post (σ.hall m) n j d)
      (σ.ticket n j f a))
    {μ} (pm : 0 < μ) {F : s.Pair → ℝ}
    (room : (reg D z i A).crate.Room F)
    (pay : ∀ b ∈ L.watch, ∀ y ∈ u.air.strip b L.R, σ.ticket n j f a y ≤ F y) :
    L.Accepts ((st.office x).wharf Ω (Ω ⊓ a)) (u.air.post (σ.hall m) n j d) 0
      (μ/2) (x.roof F) := by
  intro b hb z' hz _ y hy
  obtain ⟨home,reach⟩ := (st.office x).strait x.stays x.bus.width L.pos
    (read.honest hb) (read.prime hb) hy
  apply ((x.forms room).covers y home).down
  refine (sub_le_self _ (half_pos pm).le).trans (ge_of_tendsto (x.tendsto_sign room y)
    (reach.mono fun r hr => ?_))
  rw [← read.flat hb z' hz _ (u.air.strip_anti b (half_lt_self L.pos).le hr)]
  exact pay b hb _ hr

include x

lemma recovers [VentLaw]
    (c : σ.Pearl m n j d f) {G} (ask : σ.Covers m G (paint (r.here A.width,j)) d 1)
    (read : ReadsStrip L (Ω ⊓ a) (u.air.post (σ.hall m) n j d)
      (σ.ticket n j f a))
    {ε μ} (neon : (σ.till m G).Neon n (Ω ⊓ a) st.L.gap ε μ
      (1 / u.air.shape.duo.dim.factorial) (j * u.air.depth n) L)
    {F : s.Pair → ℝ}
    (room : (reg D z i A).crate.Room F)
    (high : (reg D z i A).crate.Room (σ.ticket n j f a))
    (both : (reg D z i A).crate.Room (F ⊔ σ.ticket n j f a))
    (pay : ∀ b ∈ L.watch, ∀ y ∈ u.air.strip b L.R, σ.ticket n j f a y ≤ F y) :
    (reg D z i A).gain F (F ⊔ σ.ticket n j f a) ≤
      ε * t.sched.harvest A + ε := by
  obtain ⟨dial,alert⟩ := neon
  have e : gap (lower ε (x.roof (σ.ticket n j f a))) (x.roof F) ≤ ε := by
    rw [← st.bid x c]
    have bank := (st.office x).bankable (n := n) (k := Ω ⊓ a) (σ.till m G)
    rw [x.sigma] at bank
    exact alert.use dial.pos.le (fun _ _ => (c.radiant.post_range ..).2) le_rfl
      bank (st.office x).rich_wharf (dial.tuned _ (st.asks x c ask))
      (Registry.strikes_free le_rfl)
      (st.accepts x read dial.rate room pay)
  refine (x.gain_le_gap room both).trans ?_
  rw [x.roof_sup room high both, gap_eq, sup_assoc, sup_comm _ (x.roof F),
    ← sup_assoc, sup_idem, sup_comm, ← gap_eq]
  exact (gap_triangle ..).trans
    (add_le_add (((x.tail high).le le_rfl bot_le).gap_le dial.pos.le le_rfl) e)

end Studio
end OAI.NumberTheory.Langlands.LatticeModifications.Worth
