module

public import OAI.NumberTheory.Langlands.Search.Tile.Route
public import OAI.NumberTheory.Langlands.Search.Tile.Bump

/-!
# Zoom configuration and spike targets

Our target cell raw tube lies in the cut of the **exact** spike score at the
sampled weight. This one-sided containment, not a lattice-level identification
of the whole score, suffices for the Gaussian argument.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile

variable {g n k : ℕ} {a : Ax g}

def zoomAt (n : ℕ) (a : Ax g) (c : ℝ) (j : ℕ) : Zoom g n a :=
  if a = 0 then
    ⟨scale n j / (N n : ℝ) ^ 2, c * scale n j / (N n : ℝ) ^ 6⟩
  else ⟨1, scale n j / (N n : ℝ) ^ 4⟩

lemma zoomAt_zero (p : Cfg g n) :
    zoomAt n (0 : Ax g) p.c (p.j 0) = ⟨p.δ, p.y0⟩ :=
  ite_eq_left rfl

lemma zoomAt_succ (p : Cfg g n) (i : Fin g) :
    zoomAt n i.succ p.c (p.j i.succ) = ⟨1, p.v i.succ⟩ := by
  simp only [zoomAt, Cfg.v, ite_eq_right i.succ_ne_zero]
  rfl

/-- End depth at a cell. -/
def Zoom.tip (z : Zoom g n a) (x : Cell g n) := z.y ((x a).2.val + 1)

lemma Zoom.tip_div (z : Zoom g n a) (x : Cell g n) (h : z.depth ≠ 0) :
    z.tip x / z.depth = rightEnd (x a).2 := by
  rw [tip, y, dy, div_mul_eq_mul_div, div_right_comm, mul_div_cancel_left₀ _ h]
  simp [rightEnd]

lemma Swath.bounds {s : Win g n} {x : Cell g n} (hs : Swath s x)
    {z : Zoom g n 0} (hz : 0 < z.band) :
    z.band * (offset g n s - 1) ≤ z.x (x 0).1 ∧
    z.x ((x 0).1.val + 1) ≤ z.band * offset g n s := by
  obtain ⟨hl, hr⟩ := mem_strip.mp hs
  have mono : Monotone z.x := by
    have dx : 0 ≤ z.dx := by rw [Zoom.dx]; positivity
    exact fun _ _ he => add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) dx)
  have := M_pos' g n
  constructor
  · refine le_trans (le_of_eq ?_) (mono hl)
    rw [Zoom.x, Zoom.origin, ite_eq_left (by rfl), Zoom.dx, colspan_zero,
      start_cast (pitchDen_dvd ..)]
    field_simp
    ring
  · refine le_trans (mono hr) (le_of_eq ?_)
    rw [Zoom.x, Zoom.origin, ite_eq_left (by rfl), Zoom.dx, colspan_zero,
      Nat.cast_add, start_cast (pitchDen_dvd ..)]
    field_simp
    ring

namespace Kits

def volume (K : Kits g n k) := ∏ a, (K a).zoom.vol

lemma unit_mul_card (K : Kits g n k) :
    K.unit * Fintype.card (Cell g n) = K.volume * 2 := by
  rw [Fintype.card_pi, Nat.cast_prod, unit, ← Finset.prod_mul_distrib]
  simp_rw [Zoom.unit_mul_card, Finset.prod_mul_distrib, prod_spread]
  rfl

variable {L : Type} [CompleteLattice L] [Ranked L]

structure Tuned (K : Kits g n k) (w : World g n L) (p : Cfg g n) : Prop extends K.OK w where
  c : w.c = p.c
  zoom (a : Ax g) : (K a).zoom = zoomAt n a p.c (p.j a)

variable {K : Kits g n k} {w : World g n L} {p : Cfg g n}

lemma OK.volume_pos (h : K.OK w) : 0 < K.volume :=
  Finset.prod_pos fun a _ => (h.kit a).zoom.vol_pos

namespace Tuned
variable (h : K.Tuned w p)
include h

lemma c_pos : 0 < p.c := h.c ▸ h.world.c_pos

lemma δ : p.δ = (K 0).zoom.band := by rw [h.zoom, zoomAt_zero]

lemma y0 : p.y0 = (K 0).zoom.depth := by rw [h.zoom, zoomAt_zero]

lemma v_succ (i : Fin g) : p.v i.succ = (K i.succ).zoom.depth := by
  rw [h.zoom, zoomAt_succ]

lemma vol (a) : (K a).zoom.vol = p.v a := by
  rw [h.zoom, Zoom.vol]
  cases a using Fin.cases
  · rw [zoomAt_zero, Cfg.v, ite_eq_left rfl]
  · rw [zoomAt_succ, show (⟨1, _⟩ : Zoom ..).band = 1 from rfl, one_mul]

lemma volume : K.volume = ∏ a, p.v a :=
  Finset.prod_congr rfl fun _ _ => h.vol _

lemma m : p.m = K.volume / (g+2).factorial := by rw [h.volume, Cfg.m]

end Tuned

variable [CutOK L] {r : Rigs g n k} {b : Bin n} {x : Cell g n} {l : Labels g n}

namespace OK
variable (h : K.OK w) (hr : r.Valid) (hs : K.Has r b x l)
include h hr hs

lemma raw_one :
    (K.path w r b x l 1).raw =
      w.G.rect (l 0) ((K 0).zoom.x (x 0).1) ((K 0).zoom.x ((x 0).1.val + 1))
        ((K 0).zoom.tip x) :=
  congrArg Tube.raw (h.step hr hs 0).focus

lemma base (a : Ax g) : (K.path w r b x l (a.val+1)).base = l 0 := by
  induction a using Fin.induction with
  | zero =>
    rw [(h.step hr hs 0).focus]
    rfl
  | succ i ih =>
    rw [(h.step hr hs i.succ).focus]
    exact ih

lemma raw_succ (i : Fin g) :
    (K.path w r b x l (i.succ.val+1)).raw ≤
      (K.path w r b x l i.succ.val).raw ⊓
        w.G.jet (l 0) i (l i.succ) ((K i.succ).zoom.tip x) := by
  rw [(h.step hr hs i.succ).focus, ← h.base hr hs i.castSucc]
  exact inf_le_inf le_rfl inf_le_left

lemma raw_le (a : Ax g) :
    (K.cell w r b x l).raw ≤ (K.path w r b x l (a.val+1)).raw := by
  induction a using Fin.reverseInduction with
  | last => exact le_rfl
  | cast i ih => exact ih.trans ((h.raw_succ hr hs i).trans inf_le_left)

end OK

lemma Tuned.target (h : K.Tuned w p)
    {F : Labels g n → Win g n → Score L} (hF : w.G.Fits p F)
    (hr : r.Valid) (hs : K.Has r b x l) (s : Win g n) :
    (K.cell w r b x l).raw ≤ (F l s).ge (weight s x) := by
  have zero : (K.cell w r b x l).raw ≤ (F l s).ge 0 :=
    le_trans (by simp) ((hF.inRange l s).1 0)
  by_cases sw : Swath s x
  swap
  · simpa [weight, sw]
  rw [weight, mask_pos sw, one_mul, ψ, partialBump,
    Fin.sum_univ_succ, ← sub_sub]
  rw [max_def]
  split
  · exact zero
  have tip (a) := (K a).zoom.tip_div x (h.kit a).zoom.depth_pos.ne'
  simp_rw [← tip, ← h.y0, ← h.v_succ]
  have ⟨hl,hr'⟩ := sw.bounds (h.kit 0).zoom.band_pos
  rw [← h.δ] at hl hr'
  refine le_trans ?_ (hF.level l s (fun i => (K i.succ).zoom.tip x) ?_ hl hr'
    (fun i => (h.kit i.succ).zoom.y_mem (x i.succ).2.isLt))
  · rw [← h.toOK.raw_one hr hs]
    exact le_inf (h.toOK.raw_le hr hs 0) (le_iInf fun i =>
      (h.toOK.raw_le hr hs i.succ).trans ((h.toOK.raw_succ hr hs i).trans inf_le_right))
  · rw [← h.c]
    exact (h.kit 0).zoom.rect (Stamp.stripe_ok (x 0).1 (x 0).2.isLt)

end Kits
end OAI.NumberTheory.Langlands.Search.Tile
