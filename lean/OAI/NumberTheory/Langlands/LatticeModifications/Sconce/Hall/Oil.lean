module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Light
public import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Tray
import OAI.NumberTheory.Langlands.LatticeModifications.Ward.Price

/-!
# Kerosene: paying the well seed in tray windows

The actual Wick follows with appropriate trays. Hot ash already
supplies payment for any windows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce


open Wall Ordnance AG Filter _root_.Topology

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p}

namespace Hall
variable {h : Hall u l}

abbrev shape (h : Hall u l) := h.g.shape h.g.base
abbrev tray (h : Hall u l) := Drift.Tray l h.shape

namespace Day
open Crochet Insertion
open FieldSetup
variable {d : h.Day} {n : d.Bir} {a : d.Packet}

namespace Packet

open Classical in
def roots (a : d.Packet) : Finset h.shape.Coast :=
  Finset.univ.image a.r.coast

lemma mem_roots {y} : y ∈ a.roots ↔ ∃ i, a.r.coast i = y := by
  simp [roots]

abbrev window (a : d.Packet) (r : h.tray) : a.r.Labels := fun i => r.labels (a.r.coast i)

variable [HaveLocale]

lemma trays (cover : Drift.Covers l) (a : d.Packet) {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) :
    ∃ (r : h.tray), (∃ V, r.Spaced a.roots V) ∧
      a.r.WellRead (a.window r) ∧
      (∀ i, d.D.A.D.crownMass ((a.window r i)ᶜ) ≤ δ) ∧
      (a.panes (a.window r) τ).Clear := by
  obtain ⟨e,pos,book⟩ := cover
  obtain ⟨_,_,fill⟩ := book h.shape a.roots
  obtain ⟨K,c,p⟩ := fill (fun _ => none) (by simp)
  have t := (tendsto_rpow_neg_atTop pos).eventually (gt_mem_nhds hδ)
  obtain ⟨H,⟨r,_,space,_,roof,g⟩,cheap⟩ := (p.and t).exists
  refine ⟨r,⟨_,space⟩,fun i => ⟨r.labels_large _,r.fixed _⟩, ?_,
    div_pos hτ (by positivity),K,c,H,fun i => roof _⟩
  intro i
  exact (g _ (mem_roots.mpr ⟨i,rfl⟩)).2.trans cheap.le

end Packet

variable [Serre.Available.{0}]

def Kerosene (d : h.Day) (n : d.Bir) : Prop :=
  ∀ (x : h.Blaze), h.Flash x.Q →
  ∀ (a : d.Packet) v B, a.Live x n v B →
  ∀ (r : h.tray), (∃ V, r.Spaced a.roots V) →
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ C in 𝓝[>] (0:ℝ),
      ∀ {Y} (k : a.X.Arrow Y) (hy : d.k.on Y) {g : Y.Notes},
        Welled a.r (d.book n) (a.window r) C g →
        (d.ward hy x.Q).PaidUpThrough (h.tone x.Q) h.home
          (k.transplant.fee a.e + t • g)

lemma Kerosene.wick [HaveLocale] (cover : Drift.Covers l)
    (k : d.Kerosene n) : d.Wick n := by
  intro x flash a v B live τ pos δ e J p
  obtain ⟨r,s,read,cost,clear⟩ := a.trays cover pos e
  obtain ⟨t,tp,ct,bill,cheap⟩ := cash ((k x flash a _ _ live r s).and
    ((gt_mem_nhds p).filter_mono nhdsWithin_le_nhds))
  exact ⟨_,read,cost,clear,t,tp,cheap.le,ct,bill⟩

lemma kerosene_hot (ash : h.HotAsh) (tenor : d.Tenor) : d.Kerosene n := by
  intro x flash _ _ _ _ _ _
  refine .of_forall fun _ => .of_forall fun _ _ _ hy _ _ => Ward.Full.through ?_ _
  exact ⟨tenor.upper hy x.Q,(d.wage hy x.Q).symm ▸ ash x.Q flash,d.weak hy x.Q⟩

end Day
end Hall
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
