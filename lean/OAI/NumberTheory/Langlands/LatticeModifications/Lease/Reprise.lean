module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Triumph
import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Title
import OAI.Combinatorics.Langlands.GapSup

/-!
# Triumph through a reindex

For reindexing by equivalences this simply says we are agnostic
to era log layout.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Topology
open scoped Ac

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type} {c : Capsule C sites}

namespace Lease

open Combinatorics.Langlands

variable {hc : c.Valid U} {L : Lease c} {v : Viewport U} {d j : ℝ}

def reindex (L : Lease c) (f : J → I) : Lease (c.reindex f) :=
  ⟨fun i => L.area (f i), L.r⟩

variable [Serre.Available.{0}]

lemma HasBox.lt_iff [U.CI] (h : L.HasBox hc v d j) (r : ℝ) :
    r < rk (L.box hc v d j) ↔
      ∃ b > 0, ∃ x > r, ∀ᶠ i in U.f, ∃ s : Finset (sites i),
        s.card * c.mass i ≤ b * c.unit i ∧ (∀ a ∈ s, ⟨i,a⟩ ∈ L.field v d) ∧
        x ≤ rk (s.sup (fun a => c.item v i a (j*d))) / (c.sound v).scale i := by
  constructor
  · intro lt
    obtain ⟨x,r,e⟩ := exists_between lt
    obtain ⟨f,hf,a,g⟩ := Capsule.approx_parcel h _ (sub_pos.mpr e)
    have g := (sub_rk_le_gap ..).trans_lt g
    have g := (hf.shows hc v (j*d)).tendsto.eventually
      (le_mem_nhds (sub_lt_sub_iff_left _ |>.mp g))
    obtain ⟨b,hb,o⟩ := hf
    exact ⟨_,hb,_,r, (o.and (a.and g)).mono fun _ k => ⟨_,k⟩⟩
  · rintro ⟨b,hb,x,r,hx⟩
    obtain ⟨f,g⟩ := U.eventually_exists.mp hx
    have hf : c.Affordable U f := ⟨b,hb,g.mono fun _ k => k.1⟩
    have a : LotList.In f U (L.field v d) := g.mono fun _ k => k.2.1
    have w := rk_mono (Capsule.covers_parcel_iff.mp (Surface.Forms.covers h) f hf a)
    exact r.trans_le ((ge_of_tendsto ((hf.shows hc v (j*d)).tendsto)
      (g.mono fun _ k => k.2.2)).trans w)

lemma HasBox.rk_reindex [U.CI] [V.CI] (r : V.Reindex U) (h : L.HasBox hc v d j)
    (h' : (L.reindex r).HasBox (hc.reindex r.tendsto) (v.reindex r) d j) :
    rk ((L.reindex r).box (hc.reindex r.tendsto) (v.reindex r) d j) =
    rk (L.box hc v d j) := by
  apply eq_of_forall_lt_iff
  intro x
  rw [h.lt_iff, h'.lt_iff]
  refine exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun _ => ?_
  symm
  exact r.eventually_iff.symm


lemma Triumph.reprise [U.CI] [V.CI] (h : L.Triumph hc j)
    (r : V.Reindex U) (s : U.Reindex V) (e : Function.LeftInverse s r) :
    (L.reindex r).Triumph (hc.reindex r.tendsto) j := by
  obtain ⟨y,t,u⟩ := h.witness
  have t' : (L.reindex r).job.JetCert V j (fun i => y (r i)) := {
    rank := t.rank.comp r.tendsto
    captures := fun _ a _ b _ c => r.tendsto.eventually (t.captures _ a _ b _ c)
  }
  refine ⟨⟨_, t', fun _ h => r.tendsto.eventually (u _ h)⟩, ?_⟩
  intro w hw d hd
  suffices ∃ v : Viewport U, v.Macro ∧ w = v.reindex r by
    obtain ⟨v,hv,rfl⟩ := this
    have H := Lease.hasBox (hc.reindex r.tendsto) hw hd t'
    have p := h.paid _ hv hd
    exact ⟨H,(p.has.rk_reindex r H).trans p.len⟩
  obtain ⟨b,hb,k⟩ := hw
  refine ⟨w.reindex s, ⟨_,hb,s.tendsto.eventually k⟩, ?_⟩
  cases w
  simp [Viewport.reindex, Function.comp_def,e _]

end Lease
end OAI.NumberTheory.Langlands.LatticeModifications
