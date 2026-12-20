/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval
public import OAI.NumberTheory.RankCircuits.Backpost.Postage
public import OAI.NumberTheory.RankCircuits.Backpost.Run
public import OAI.NumberTheory.RankCircuits.Tunnel.DeckMass

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Backpost

open NSA Growth Igneous Square HX HX.Obj

set_option synthInstance.maxSize 4096

/-- A much smaller packing into a bigger slot. -/
structure Wrap (s t : Slot) : Type where
  src : s.Good Camp.main.u
  tgt : t.Good Camp.main.u
  thin : s.mu ≺ₐ[gS.v] t.mu

namespace Wrap

variable {s t : Slot} (h : Wrap s t)

def count (_h : Wrap s t) : ℕˢ := ★[a := s.mu, b := t.mu](⌈b/a⌉₊)

abbrev countI := HFin h.count

@[trop_unfold] abbrev width : ℝˢ := (h.count : ℝˢ) * s.mu

theorem bounds : 0 < h.count ∧ t.mu ≤ h.width ∧ h.width ≤ t.mu + s.mu := by
  have ps : 0 < s.mu := by trop
  have pt : 0 < t.mu := by trop
  unfold width count
  standardize with ps pt
  exact ⟨by positivity, (div_le_iff₀ ps).mp (Nat.le_ceil _), by
    rw [← le_div_iff₀ ps,add_div,div_self ps.ne']
    exact (Nat.ceil_lt_add_one (by positivity)).le⟩

instance : Nonempty h.countI := by
  have := h.bounds.1
  unfold countI
  standardize with this
  exact ⟨⟨0,this⟩⟩

theorem card : hcard h.countI = h.count := by
  unfold countI
  standardize; simp

theorem mod_count : Camp.main.G.Mod (h.count : ℝˢ) := by
  trop [h.src,h.tgt,h.bounds]

instance : Camp.main.G.Small h.countI :=
  ⟨inferInstance,by rw [h.card]; exact h.mod_count⟩

variable (z : Archive)

include h in
theorem live_src : z.main.Live s := by trop [h.src]

include h in
theorem live_tgt : z.main.Live t := by trop [h.tgt]

theorem run : z.main.Run h.count s.mu h.width := by
  trop [h.src,h.tgt,h.bounds]


def stamp (i : h.countI) : z.main.X s ⟶ₕ z.main.X t :=
  (z.main.ev t h.width).comp (z.main.runIn s.mu h.width i)

theorem legal : Legal (h.stamp z) := by
  unfold stamp; legal


theorem surj : (Hom.copi (h.stamp z)).Surjective := by
  have e : Hom.copi (h.stamp z) =
      (z.main.ev t h.width).comp (Hom.copi (z.main.runIn s.mu h.width (n := h.count))) := by
    refine Hom.pi_left_ext (fun i => ?_)
    rw [Hom.copi_comp_single (hf := h.legal z), Hom.comp_assoc, Hom.copi_comp_single]
    exact rfl
  rw [e]
  exact (z.main.ev_surj (h.live_tgt z) (h.run z).2.1 (by trop [h.bounds])).comp
    ((h.run z).fill (by trop)).2

/-- Overfill to get stamps jointly surjective. -/
def postage : Postage (z.stageView s) (z.stageView t) h.countI where
  stamp := h.stamp z
  legal := h.legal z
  surj := h.surj z
  v_unit := (z.main.volumeUnit_X_eq_dim h.src).symm
  w_unit := (z.main.volumeUnit_X_eq_dim h.tgt).symm
  tight := by
    unfold Chart.Tiny Chart.rel
    rw [h.card,z.unit_stageView h.src,z.unit_stageView h.tgt,
      ← Scale.res_mul h.mod_count (by trop [h.src])]
    rtrop [h.src,h.tgt,h.bounds,h.thin]

def mail := (h.postage z).mail

theorem legal_mail : Legal (h.mail z) := (h.postage z).legal_mail
theorem embeds : Arena.Embeds (h.mail z) := (h.postage z).embeds

end Wrap
end OAI.NumberTheory.RankCircuits.Backpost
