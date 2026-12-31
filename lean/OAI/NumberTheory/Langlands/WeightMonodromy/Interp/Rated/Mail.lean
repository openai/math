module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Dial
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Handy
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Layout
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.LayoutOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Hearth
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag

/-!
# Shipping wound observations with a cartridge

Receiver-approximation rule turns line readings into cheap inputs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open GaloisReciprocity Tiles Block Logic.Langlands.Pulse Real Lab

variable [Scope] [Clock]

variable [PeriodRings] {p : ℕ} [Fact p.Prime]
variable {X : Input p} {K : ℝ} {d : ℕ}
variable {s : ∀ [Tick], Side} {b : ∀ [Tick], Band}

variable {m : ∀ [Tick], ℕ} {c : ∀ [Tick], Cartridge X m}

structure Rated (K : ℝ) (d : ℕ) (c : ∀ [Tick], Cartridge X m) : Prop where
  depth : Often (0 < m)
  ok : Often (c.Valid X.q K d)

namespace Rated

open Analysis.Langlands

variable (h : Rated K d c)
include h

omit [Clock] in
lemma works : Often c.L.Works := by pulse [h.ok] with h; exact h.works
omit [Clock] in
lemma climate : Often c.C.Valid := by pulse [h.ok] with h; exact h.climate
omit [Clock] in
lemma slot : Often c.L.F.SlotLaw := works_slot h.works

lemma bench (s : ∀ [Tick], Side) (g : Often b.Good) (w : Moderate rate (glim b.w⁻¹)) :
    Bench c.L s b where
  good := g
  width := w
  reg := by pulse [h.ok,g] with h g; exact h.regular s g
  energy := by
    apply ((limited_std K).moderate.mul (w.pow d)).of_abs_le
    pulse [h.ok,g] with h g
    rw [abs_of_nonneg (div_nonneg (Shape.energy_nonneg _) (g.vol_pos _).le)]
    exact ((div_le_iff₀ (g.vol_pos _)).mpr (h.energy s g)).trans (le_abs_self _)

lemma journey (s : ∀ [Tick], Side) (g : Often b.Good) (w : Moderate rate (glim b.w⁻¹)) :
    Journey c.L s b := by
  have t := h.bench s g w
  refine ⟨t,fun i => h.bench s ?_ (t.widthCell i)⟩
  pulse [g] with g
  exact g.cell _

variable {A B : ∀ [Tick], Alphabet}

lemma mild_paint (r : ∀ [Tick], (c.pix s b).pane → Port B A)
    (t : ∀ [Tick], ℝ) (g : Moderate base (glim (t^2 * log (Nat.card B)))) :
    Mild ((c.pix s b).paint c.L.F (fun i => c.C.tag (r i) t)) :=
  Mild.paint _ h.slot (fun i => mild_tag h.climate (r i) g)

lemma marker (r : ∀ [Tick], (X.ρ.level m).G → Port B A) (big : Often (1 < Nat.card B)) :
    Mild (c.marker s b r) := by
  apply h.mild_paint
  suffices glim (((√(log (Nat.card B)))⁻¹)^2 * log (Nat.card B)) = 1 by
    rw [this]; exact moderate_one
  pulse [big] with g
  have a : 0 < log (Nat.card B) := log_pos (by exact_mod_cast g)
  rw [inv_pow,sq_sqrt a.le,inv_mul_cancel₀ a.ne']

lemma marker_ok (hb : Bench c.L s b)
    {A B : ∀ [Tick], ALab finiteKit} (r : ∀ [Tick], (X.ρ.level m).G → Port B.lab A.lab)
    (killA : Often (∀ x : A, p^m • x = 0)) (killB : Often (∀ x : B, p^m • x = 0))
    (big : Often (1 < Nat.card B))
    (ratio : Often (log (Nat.card A) ≤ X.q * log (Nat.card B)))
    (read : Often (Winding.IsReading X.ρ m (X.ρ.level m) Set.univ A B
      (fun g => (r g).piece))) :
    Handy (c.marker s b r) := by
  let cost : ∀ [Tick], ℝ := K * (cap / b.w)^d
  have mc : Moderate rate (glim cost) := by
    dsimp [cost]
    simp only [div_eq_mul_inv,glim_mul,glim_pow,glim_cap]
    exact (limited_std K).moderate.mul ((moderate_self.mul hb.width).pow _)
  have : Often (∃ (y : (c.L.slot s b).Flag A.lab) (R : ℝ),
      0 ≤ R ∧ R ≤ cost ∧ y.InRange (-R) R ∧
      (c.L.fee s b).toll R y ≤ ↑(cost * b.vol s : ℝ) ∧
      dist y (c.marker s b r) ≤ K / cap) := by
    pulse [h.ok,hb.good,killA,killB,big,ratio,read] with v g a b f l r'
    exact v.approx s g A B r a b f l r' cap_ge
  obtain ⟨y,key⟩ := often_exists.mp this
  obtain ⟨R,key⟩ := often_exists.mp key
  have n : 0 ≤ glim R := by pulse [key] with k; exact k.1
  refine Handy.of_approx h.works hb (y := y) (h.marker r big) ?_ n ?_ ⟨cost,mc,?_⟩
  · apply Hazy.symm
    apply hazy_iff.mpr
    have z : Negligible base (glim (K/cap)) := by
      simp only [div_eq_mul_inv,glim_mul,glim_inv,glim_cap]
      exact (limited_std K).moderate.mul_negligible
        ((negligible_inv rich.pos.ne').mpr between.not_moderate)
    apply z.mono
    apply leO_of_abs_le
    pulse [key] with k
    rw [abs_of_nonneg dist_nonneg]
    exact k.2.2.2.2.trans (le_abs_self _)
  · pulse [key] with k; exact k.2.2.1
  · pulse [key] with k; exact k.2.2.2.1

lemma listen_marker (hb : Bench c.L s b)
    (r : ∀ [Tick], (X.ρ.level m).G → Port B A) (good : Handy (c.marker s b r))
    (big : Often (1 < Nat.card B))
    {t : ∀ [Tick], ℝ} (ht : Often (0 ≤ t))
    (size : Moderate base (glim (t^2 * log (Nat.card B)))) :
    Handy ((c.pix s b).paint c.L.F (fun i => c.C.tag (r (c.wire s b i)) t)) := by
  let k : ∀ [Tick], ℝ := t * √(log (Nat.card B))
  have nn : 0 ≤ glim k := by pulse [ht] with g; exact mul_nonneg g (sqrt_nonneg _)
  have mk : Moderate base (glim k) := by
    have e : glim k ^ 2 = glim (t^2 * log (Nat.card B)) := by
      pulse [big] with g
      dsimp [k]
      rw [mul_pow,sq_sqrt (log_pos (by exact_mod_cast g)).le]
    exact moderate_of_moderate_sq (e.symm ▸ size)
  refine (good.scale h.works hb nn mk).congr (hazy_of_eq ?_)
  pulse [big,h.slot,h.climate,nn] with g s' c' n
  rw [Cartridge.marker, ← Pixel.paint_scale _ s']
  congr 1
  funext i
  rw [c'.scale_tag _ _ n]
  dsimp [k]
  rw [mul_inv_cancel_right₀ (sqrt_pos.mpr (log_pos (by exact_mod_cast g))).ne']

end Rated

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
