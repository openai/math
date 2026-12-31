module

public import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.Silver
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Transmit
public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel
public import OAI.NumberTheory.Langlands.LatticeModifications.Yellow
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Beat
import OAI.NumberTheory.Langlands.LatticeModifications.PointFull

/-!
# Products of pilot deletion

Signals earned back on old word from a loosened pilot:
* Relay transmitting deep payments via leak;
* Silver: small, deep sensor capturing lots on a reflected job;
* Lead: sensor in two missions (rank here, lot detection here and there).

Thus availability with arbitrary precision gives triumph and leads on
the old word (with no reflection).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter Terrain
open scoped _root_.Topology

variable {I : Type} [GenericKit.{0}] [Serre.Available.{0}]

namespace Lease

variable {U : UFrame I} [U.CI] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type} {c : Capsule C sites} {L : Lease c} {hc : c.Valid U} {j : ℝ}

omit [GenericKit] [Serre.Available] in
private lemma one_v : (Viewport.one U).Macro :=
  ⟨1,one_pos,.of_forall fun _ => le_rfl⟩

lemma roof_full (roof : ∀ v : Viewport U, v.Macro → L.Roof hc v)
    (hj : 0 < j) (p : ∀ v : Viewport U, v.Macro → L.Paid hc v 1 j) :
    L.job.Full U j := by
  apply full_of_clip (hc := hc)
  intro ε he
  have near : ∀ᶠ x in 𝓝[<] j, 0 ≤ x ∧ x < j ∧ L.r j - ε < L.r x := by
    exact (eventually_nhdsWithin_of_eventually_nhds (le_mem_nhds hj)).and
      (eventually_mem_nhdsWithin.and
        ((roof _ one_v).continuous.continuousWithinAt.tendsto.eventually
          (lt_mem_nhds (sub_lt_self _ he))))
  obtain ⟨x,hx,hxj,xe⟩ := near.exists
  have hb := sub_pos.mpr hxj
  refine ⟨_,hb,sub_le_self _ hx, fun v hv => ⟨(p v hv).has, ?_⟩⟩
  obtain ⟨a,ha⟩ := exists_gt j
  have h := (p v hv).secant
    ((roof v hv).paid_down one_pos hx hxj.le (p v hv)) one_pos
    (roof v hv).continuous.continuousOn ((roof v hv).mono.mono (fun _ k => k.1))
    hx hxj.le ha
  rw [mul_one] at h
  rw [mul_comm]
  exact (mul_lt_mul_of_pos_left xe hb).trans_le h

lemma triumph
    (roof : ∀ v : Viewport U, v.Macro → L.Roof hc v)
    (hj : 0 < j)
    (relay : ∀ η > 0, Nonempty (Relay L U j η))
    (shallow : ∃ s : Viewport U, s.width = 1 ∧ ∃ D > 0, L.Paid hc s D j)
    (silver : ∀ η > 0, L.job.Silver U j η)
    (lead : ∀ η > 0, ∃ K, L.job.Strong U j K ∧ L.job.Small U j K η) :
    L.Triumph hc j := by
  have pay v hv d (hd : 0 < d) := (roof v hv).transmit hj relay shallow hv hd
  have full := roof_full roof hj (fun v hv => pay v hv _ one_pos)
  obtain ⟨K,hk,sk,-⟩ := PointJob.select (v := j) (L.positive U) (fun _ _ => True)
    (fun η h => (lead η h).imp fun _ k => ⟨k.1,k.2, .of_forall fun _ => trivial⟩)
  exact ⟨⟨K,PointJob.of_silver silver full (L.positive U) hj hk sk,hk⟩, fun v hv _ => pay v hv _⟩

end Lease

namespace Notary.Claim

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [VelocityKit.{0}] {B : Backdrop} {T : I → WireSys B.N}
  (U : UFrame I) (z : I → Badge → ℕ) (A : Badges)
  (p q : Claim S T)

/-- Enlarged tolerances for lead, but relay and silver at `η`. -/
structure Kiln (η : ℝ) : Prop where
  relay : Nonempty ((p.lease z A).Relay (p.run.during U) p.u η)
  silver : (p.lease z A).job.Silver (p.run.during U) p.u η
  more ε : η < ε → ∃ x, (p.session z A).strong U x ∧
    (p.session z A).small U x ε ∧ (q.session z A).strong U x

variable {U z A p q} {D : Daylight S}

lemma daisy_of_kiln (b : p.o.Bright p.l D) (g : p.Glow D U z A)
    (y : Yellow U z A p q)
    (k : ∀ η W, 0 < η → Pilot U z A p q η W → Kiln U z A p q η) :
    Daisy U z A p q := by
  have := g.ci
  have := (p.run.down U).ci
  have fills η (he : 0 < η) :=
    (y η he).elim fun W => k η W he
  have leads : p.Leads U z A q :=
    fun ε he => (fills _ (half_pos he)).more _ (half_lt_self he)
  obtain ⟨a,m,u⟩ := g.dawn
  obtain ⟨_,dawn⟩ := m.firstLight
  refine ⟨⟨b.valid m.valid, Lease.triumph
    (fun _ => b.roof m.valid m.ordinary m.slots m.native dawn)
    u.1 (fun _ h => (fills _ h).relay) (b.shallow m g.fits u)
    (fun _ h => (fills _ h).silver) ?_⟩, leads⟩
  intro η h
  obtain ⟨x,s,t,-⟩ := leads η h
  exact ⟨p.run.lifted x,s,t⟩

end Notary.Claim
end OAI.NumberTheory.Langlands.LatticeModifications
