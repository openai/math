module

public import OAI.NumberTheory.Langlands.Search.Tile.Schedule
import OAI.NumberTheory.Langlands.Search.Tile.Plan
import OAI.NumberTheory.Langlands.Search.Tile.Successive
import OAI.NumberTheory.Langlands.Search.ScaleSmall

/-! Budget limit for the constructed schedule. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open Filter Topology

namespace Successive

def allowance (g k : ℕ) : ℝ :=
  (g+1 : ℝ) * (4/k) / (fullMean g / 2) + 1/k

lemma limit (g : ℕ) : Tendsto (allowance g) atTop (𝓝 0) := by
  unfold allowance
  simpa only [mul_zero,zero_div,add_zero] using
    (((tendsto_const_nhds (x := (4:ℝ))).div_atTop tendsto_natCast_atTop_atTop).const_mul
      (g+1 : ℝ) |>.div_const (fullMean g / 2)).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)

def Small (g n k : ℕ) : Prop :=
  0 < mean g n ∧
  ((g+1 : ℝ) * drift k n + (g+2) / B n) / (mean g n / 2) ≤ allowance g k

lemma small {I : Type} (d : Setup I) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ x in d.W.f, Small d.g (d.n x.2) k := by
  have van (q : ℝ) := (tendsto_const_nhds (x := q)).div_atTop (B_atTop'.comp d.W_n_top)
  have h := (((van 3).const_add (4/k : ℝ)).const_mul (d.g+1 : ℝ) |>.add (van (d.g+2))).div
    ((Asym.mean_lim d).div_const 2) (half_pos (fullMean_pos d.g)).ne'
  rw [add_zero, add_zero] at h
  have lt : (d.g+1 : ℝ) * (4/k) / (fullMean d.g / 2) < allowance d.g k :=
    lt_add_of_pos_right _ (by positivity)
  filter_upwards [(Asym.mean_lim d).eventually (lt_mem_nhds (fullMean_pos d.g)),
    h.eventually (gt_mem_nhds lt)] with x p q using ⟨p,q.le⟩

lemma budget {g n k : ℕ} [NeZero k] {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {w : World g n L} {J : Meter L} {c : Paints g n k} {K : Kits g n k}
    (s : Win g n) (hc : c.OK) (hk : K.OK w)
    {j : Ax g → ℕ} (h : ∀ a, K.Funded w J c a (j a)) (sm : Small g n k) :
    K.Budget w J (allowance g k) := by
  have : Nonempty (Bin n) := ⟨s.1⟩
  have b := Kits.balance_bound hk hc h s le_rfl
  have pos := half_pos sm.1
  refine ⟨c,hc,(div_le_iff₀ pos).mpr ?_⟩
  rw [Nat.cast_add, Nat.cast_one] at b
  linear_combination b + (div_le_iff₀ pos).mp sm.2

end Successive

local instance (g n k : ℕ) (a : Ax g) : Nonempty (Paint g n k a) :=
  ⟨⟨fun _ _ => Classical.ofNonempty⟩⟩

public theorem scheduling : Scheduling := by
  intro I d L _ _ _ w J ce hw
  refine ⟨_,Successive.limit d.g,?_⟩
  intro k hk
  have : NeZero k := ⟨hk.ne'⟩
  have room : ∀ᶠ i in d.U.f, Paints.Room d.g (d.n i) k :=
    d.snd.eventually_iff.mp (Asym.paints_room d k)
  obtain ⟨c,hc⟩ := d.U.eventually_exists.mp (room.mono fun _ => Paints.exists_ok)
  have wins : ∀ᶠ i in d.U.f, Nonempty (Win d.g (d.n i)) :=
    ((B_atTop.comp d.n_top).eventually (eventually_gt_atTop 2)).mono
      fun _ h => win_nonempty d.g h
  have b : ∀ᶠ i in d.U.f, Nonempty (Bin (d.n i)) :=
    wins.mono fun _ h => h.map Prod.fst
  filter_upwards [d.snd.tendsto.eventually wins, d.snd.tendsto.eventually hw,
    d.snd.tendsto.eventually hc, Successive.small d k hk, Successive.funded d w J c b ce]
    with x win ok paint sm h
  obtain ⟨s⟩ := win
  obtain ⟨K,hK⟩ := h
  have kt : K.OK (w x.2) := ⟨ok,fun a => (hK a).ok⟩
  refine ⟨K,⟨kt,ce _,fun a => ?_⟩,fun a => (hK a).flush,
    Successive.budget s paint kt hK sm⟩
  rw [(hK a).zoom, ce]
  rfl

end OAI.NumberTheory.Langlands.Search.Tile
