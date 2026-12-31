module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Rise
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Recorder.Local.PairRide
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Slate.SlateBatch
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Launchpad
public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Common
import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Supply
public import OAI.NumberTheory.Langlands.Rack.Transfer

/-!
# Launch via Rise and Dawn posting

At each tile width and each zoom scale choose stage using the
dais recorder and the posting/calculation theorem. Leads to
launchpad: conductor gives service for probes and active tickets;
eventually in width can read each shifted pigment from active
ticket, and thus clear.

-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight


open Arrows EN _root_.Filter Thick Restr Restr.Packet
open scoped Dawn.Common

variable [Env] [Dawn.Common] [LiftGeo.SolidAPI] [ProbeAPI]
   [Rack.TransferWorks.{0,0}] (sm : SmoothingAPI.{0})

namespace Hop

variable {K P : GField} {r : Request K P} {v : FinPlace P} {δ : ℝ}
  {L : Loom (weights P)} {A : Layer r L}
  (hl : A.press.Law)
  {b : Jets.Projection (L.world.loc v) K r.anchor} (hk : A.Kites v b)
  (p : LiftPack L.world (weights P))
  (d : Dais p.S δ v v.p)
  (ρ : Gp v.p → K.G)
  (Ω Ξ : Type) [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ]
  (D Λ : PosReal)

def Fits (r : Request K P) (v : FinPlace P) (D : ℝ) (m : Marker K.G) : Prop :=
  (r.phase v).cost (m.band.profile m.order) ≤ D

include sm hk hl

theorem station :
    ∃ (H : Dawn.Stage A.press.rooms (A.press.tile D) (Ω × Ξ)) (z : Basket H.ladder H.X v v.p δ),
      H.Valid Λ (.canonical _ δ) ∧
        ∀ (q : Slate K.G (Probe Ω (p := v.p))) (s : Shot q.q),
          d.Covers p.L b ρ q s D → q.Batch ρ s (Fits r v D) →
            Served ρ q s H z := by
  let X := A.press.tile D
  have hx := A.len_tile_pos hl D.property
  let row := L.dest p X
  have unit : row.dim = 1 := p.L.gen.dim _
  obtain ⟨S,⟨u⟩⟩ := LMS.Stage.HaveRuler.exists_ruler p.S _
    (L.postScale_pos X Λ.property hx)
  let o := (S.builder (u.rect p.rect) row.grade ((d.R u).register (Ω × Ξ))).build
  let H := L.dawn p X u Λ.property hx o
  let R := d.station u
  refine ⟨H, ⟨R.cab Ω Ξ, R.cell row o sm⟩, L.valid_dawn .., ?_⟩
  intro q s hc hf
  obtain ⟨c,pass,active⟩ := hc u
  obtain ⟨F,hmail,hflow⟩ := R.ticket_mail row o sm unit (H.hall v) q s c (pass Ξ)
  refine ⟨F,hmail,?_⟩
  have read (w : PosReal) (m) (h : Fits r v D m) :
      H.T v (pigment A.press D v m q.N w) =
        S.see (row.blockFrame rfl) (H.hall v) (Dais.hoist p.L b u D m (q.N*w)) := by
    have e : (L.windows v).readLocal (A.press.rooms v X) (b.kite D m (q.N*w)) =
        pigment A.press D v m q.N w :=
      hk D _ _ _ m.order_pos (mul_pos q.height_pos w.property) h
    rw [← e]
    exact L.dawn_read p X u Λ.property hx o v _
  intro m hm
  rw [funext fun i => read q.w _ ((hf m hm).2 i), read q.v _ (hf m hm).1]
  exact hflow _ _ (active m hm)

theorem launchpad (hd : d.Ready p.L b ρ) :
    Nonempty (Launchpad Ω Ξ A.press v ρ δ) := by
  choose H z hv hs using station sm hl hk p d ρ Ω Ξ
  refine ⟨⟨H,z,hv,?_⟩⟩
  intro q
  obtain ⟨s,hot⟩ := hd q
  have hot' : ∀ᶠ D in atTop, q.Batch ρ s (Fits r v D) :=
    q.batch _ _ (fun m => eventually_ge_atTop _)
  have t : Tendsto (fun D : PosReal => D.val) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    let b : PosReal := ⟨max 1 a, zero_lt_one.trans_le (le_max_left ..)⟩
    exact (eventually_ge_atTop b).mono fun D h => (le_max_right ..).trans h
  exact ⟨s, (t.eventually (hot.and hot')).mono fun D h Λ => hs D Λ q s h.1 h.2⟩

end Hop

include sm
public theorem launchProof [Rise] : LaunchTheorem := by
  obtain ⟨c,hc,build⟩ := Rise.build
  refine ⟨c,hc,?_⟩
  intro K P r hr v ρ σ hσ hg δ hδ Ω Ξ _ _ _ _
  obtain ⟨L,A,p,b,d,law,price,kites,ready⟩ := build r hr v ρ σ hσ hg δ hδ
  exact ⟨_,law,price,Hop.launchpad sm law kites p d ρ Ω Ξ ready⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
