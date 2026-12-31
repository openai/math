module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Snowcard

/-!
# Curling

Fired near-bank slot templates at any diagonal, one card per template.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}


namespace Snowcard

variable (c : Snowcard S)

def Stable (ν L : ℝ) : Prop :=
  (Fintype.card c.I:ℝ) ≤ L ∧
  (∑ j : c.I, c.mass j.val) ≤ L ∧ ∀ j : c.I, ν ≤ c.mass j.val

lemma stable_of_large :
    ∀ᶠ L : ℝ in atTop, c.Stable (1/L) L := by
  apply (eventually_ge_atTop _).and ((eventually_ge_atTop _).and ?_)
  exact eventually_all.mpr fun j =>
    (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop tendsto_id).eventually
      (ge_mem_nhds j.property)

structure Curl (D : Dress) (m : Micro) where
  tray : c.I → Rates.Tray S.clock (D.shelf m)

variable {c}

namespace Curl

variable (g : Curl c D m)

abbrev spins (θ α : ℝ) : Spokes S D m where
  I := c.I
  tray := g.tray
  loss j := c.loss θ α j.val

structure Ready (client : Client b D) (r : ℝ) : Prop where
  hires (j z) : client.Hires 1 ((g.tray j).leaf z)
  fits : Rates.Tray.Fits g.tray
  mass (j) : (g.tray j).mass = c.mass j.val
  coarse (j z) : ((D.shelf m).worker ((g.tray j).leaf z)).2 = false
  variant (j z) : ((g.tray j).row z).1 = none
  panel (j z) : ((g.tray j).row z).2.1 = S.clock.reads (c.panel j)
  recut (j z) : ((g.tray j).row z).2.2.val ∈ Set.Icc 0 r

lemma Ready.sound {client : Client b D} {r ν L θ α} (h : g.Ready client r)
    (s : c.Stable ν L) : (g.spins θ α).Sound client L where
  hires := h.hires
  fits := h.fits
  count := s.1
  mass := le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => h.mass j)) s.2.1

end Curl

end Snowcard

open scoped Classical

structure Skating (S : FieldSetup F) (f : Face) (D : Dress) (m : Micro) (θ α : ℝ) where
  face : D.f ⊆ f
  rink : Rink S D m
  card : Snowcard S
  curl : card.Curl D m
  diag : Option (Offset S.n F)
  zero : diag = none → card = 0

namespace Skating

variable {θ α : ℝ} (s : Skating S f D m θ α)

abbrev skater : Skater S f D m where
  face := s.face
  rink := s.rink
  spokes := s.curl.spins θ α
  diag := s.diag
  center _ := s.diag.getD 1
  eq_center j := by
    cases e : s.diag
    · have : IsEmpty s.card.I := (s.zero e).symm ▸ inferInstanceAs (IsEmpty (Snowcard.I (S:=S) 0))
      exact (this.false j).elim
    · simp

abbrev request := s.skater.request

abbrev right (j : s.card.I) := s.skater.right j

variable {client : Client b D} {r : ℝ}

lemma pointed (h : s.curl.Ready client r) (j) :
    s.skater.Pointed j (s.card.panel j) r where
  coarse z := by
    rw [Hire.finer,(s.skater.layout_right j).leaf]; exact h.coarse _ _
  variant z := by
    change (s.skater.proj.hire.row z).1 = _
    rw [(s.skater.layout_right j).row]; exact h.variant _ _
  reads z := by
    change (s.skater.proj.hire.row z).2.1 = _
    rw [(s.skater.layout_right j).row]; exact h.panel _ _
  recut z := by
    change (s.skater.proj.hire.row z).2.2.val ∈ _
    rw [(s.skater.layout_right j).row]; exact h.recut _ _

lemma right_mass (h : s.curl.Ready client r) (j : s.card.I) :
    s.skater.proj.g.mass m (some (s.right j)) = s.card.mass j.val :=
  (s.skater.layout_right j).mass.trans (h.mass j)

end Skating

namespace Antenna

variable [GenericKit.{0}] (a : Antenna S B b f t)

structure Pocket (θ α μ : ℝ) where
  cards : Finset (Snowcard S)
  ν : ℝ
  L : ℝ
  pos : 0 < ν
  stable : ∀ c ∈ insert 0 cards, c.Stable ν L
  loss : ∀ c ∈ cards, ∀ j : c.I, ν ≤ c.loss θ α j.val
  saved : ∀ c ∈ cards, a.s.u + ν ≤ a.insurance θ α c
  fits : ∀ k, 0 ≤ k → μ ≤ a.pulseWeight ⬝ᵥ k → ∃ c ∈ cards, a.feeCap θ α c ≤ k

lemma fillPocket {μ θ α} (h : a.s.u < μ) (hθ : θ ∈ Set.Ioo (0:ℝ) 1)
    (margin : a.s.u < θ^6 * μ) (hα : 0 < α) :
    Nonempty (a.Pocket θ α μ) := by
  obtain ⟨cards,hc,fits⟩ := a.pocket h hθ margin hα
  have stable : ∀ᶠ L : ℝ in atTop, ∀ c ∈ insert 0 cards, c.Stable (1/L) L :=
    (eventually_all_finset _).mpr fun c _ => c.stable_of_large
  have save : ∀ᶠ L : ℝ in atTop, ∀ c ∈ cards, a.s.u + 1/L ≤ a.insurance θ α c := by
    refine (eventually_all_finset _).mpr fun c h => ?_
    have lim : Tendsto (fun L => a.s.u + 1/L) atTop (𝓝 a.s.u) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id).const_add a.s.u
    exact lim.eventually (ge_mem_nhds (hc c h))
  have loss : ∀ᶠ L : ℝ in atTop, ∀ c ∈ cards, ∀ j : c.I, 1/L ≤ c.loss θ α j.val :=
    (eventually_all_finset _).mpr fun c _ => eventually_all.mpr fun j =>
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id).eventually
        (ge_mem_nhds (mul_pos (mul_pos hθ.1 hα) j.property))
  obtain ⟨L,hL,s,g,l⟩ := ((eventually_gt_atTop 0).and (stable.and (save.and loss))).exists
  exact ⟨cards,_,L,one_div_pos.mpr hL,s,l,g,fits⟩

namespace Pocket

variable {a} {θ α μ r : ℝ} {client : Client b D} {K : Set (Offset S.n F)}
    (p : a.Pocket θ α μ)

structure Qualified (client : Client b D) (K : Set (Offset S.n F))
    (r : ℝ) (s : Skating S f D m θ α) : Prop where
  ready : s.curl.Ready client r
  rink : s.rink.Sound client t K
  diag : ∀ x ∈ s.diag, x ∈ K ∧ s.card ∈ p.cards

variable {p} {s : Skating S f D m θ α}

lemma Qualified.insured (h : p.Qualified client K r s) :
    s.skater.Insured a.span a.s.u θ r p.ν := by
  intro x hx
  have hc := (h.diag x hx).2
  exact ⟨_,fun j => ⟨s.pointed h.ready j,p.loss _ hc j⟩,p.saved _ hc⟩

lemma Qualified.stable (h : p.Qualified client K r s) :
    s.card.Stable p.ν p.L := by
  apply p.stable
  cases e : s.diag with
  | none => rw [s.zero e]; exact Finset.mem_insert_self ..
  | some x => exact Finset.mem_insert_of_mem (h.diag x e).2

lemma Qualified.sound (h : p.Qualified client K r s) :
    s.skater.Sound client t K p.L :=
  ⟨h.rink,h.ready.sound _ h.stable,fun x hx => (h.diag x hx).1⟩

end Pocket
end Antenna
end OAI.NumberTheory.Langlands.LatticeModifications.Point
