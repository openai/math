module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle.Canvas
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Index.Clash

/-!
# Turning the sails
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands FF Witt OAI.NumberTheory.Langlands.Witt Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle

open Pricing Index Play Digit Digit Costume

variable [Theory] [WittData] {p : ℕ} [Fact p.Prime] {I : Type}

open Studio Matrix
open scoped Matrix.Norms.Elementwise

variable [Fintype I] [DecidableEq I]
variable {n : ℕ} {t : Taper} {a : Aim} {v : ℝ} {c : I → Shade}
variable {M N : Change I (Bath p (a.collar t))}

omit [DecidableEq I] in
private lemma mono_preserve {F : Matrix I I (Bath p (a.collar t))} (h : ‖F‖ ≤ 1)
    (b : Shade) : ∀ z ∈ canvas p n t a v (fun _ : I => b),
      F *ᵥ z ∈ canvas p n t a v (fun _ => b) := by
  intro z hz
  apply mem_canvas.mpr
  intro i
  exact Submodule.sum_mem _ (fun j _ => cord.mul ((norm_entry F i j).trans h)
    (mem_canvas.mp hz j))

lemma mono_roll (h : Safe M) (b : Shade) :
    roll M (canvas p n t a v (fun _ => b)) = canvas p n t a v (fun _ => b) :=
  roll_eq (mono_preserve h.front b) (mono_preserve h.rear b)

lemma roll_lining (h : Safe M) :
    roll M (lining p I n t a v) = lining p I n t a v := mono_roll h 2

omit [DecidableEq I] in
lemma error_lands {F : Matrix I I (Bath p (a.collar t))} (h : ‖F‖ ≤ pRad p (2 * t.D))
    {z} (k : z ∈ canvas p n t a v c) :
    F *ᵥ z ∈ lining p I n t a v :=
  mem_canvas.mpr fun i => Submodule.sum_mem _ (fun j _ => cord.dampen
    ((norm_entry F i j).trans h) (mem_canvas.mp k j))

variable (n v c M) in
def turned := roll M (canvas p n t a v c)

lemma turned_lower (h : Safe M) : lining p I n t a v ≤ turned n v c M := by
  rw [←roll_lining h]
  exact roll_mono lining_le

lemma turned_upper (h : Safe M) : turned n v c M ≤ canvas p n t a v (fun _ => 0) := by
  rw [←mono_roll h]
  exact roll_mono canvas_cold

lemma shell_turned (h : Safe M) (g : 0 ≤ v) :
    Shell n (turned n v c M) (lining p I n t a v) :=
  (shell_canvas g).squeeze (turned_upper h) le_rfl (turned_lower h)

lemma turned_near_le (k : Safe N) (e : dist M.val N.val ≤ pRad p (2 * t.D)) :
    turned n v c M ≤ turned n v c N := by
  rw [dist_eq_norm] at e
  apply roll_le.mpr
  intro z hz
  have d := turned_lower (c:=c) k (error_lands e hz)
  rw [sub_mulVec] at d
  simpa using (turned n v c N).add_mem d (roll_mem N hz)

lemma turned_near (h : Safe M) (k : Safe N) (e : dist M.val N.val ≤ pRad p (2 * t.D)) :
    turned n v c M = turned n v c N :=
  (turned_near_le k e).antisymm (turned_near_le h (by rw [dist_comm]; exact e))

variable (n c M) in
def echo : Vessel p n I := shadow n (turned n 0 c M)

lemma echo_near (h : Safe M) (k : Safe N) (e : dist M.val N.val ≤ pRad p (2 * t.D)) :
    echo n c M = echo n c N := by rw [echo, echo, turned_near h k e]

theorem echo_spin [Laws] (h : Safe M) : Spin t c a.s (echo n c M) where
  pos := a.pos.le
  cage := {
    hot := by rw [←shadow_canvas]; exact shadow_mono (turned_lower h)
    cold := by rw [←shadow_canvas]; exact shadow_mono (turned_upper h)
  }
  len := by
    rw [echo, Index.inner, ←shadow_canvas, ←shadow_canvas,
      (shell_turned h le_rfl).gap_eq, (shell_canvas le_rfl).gap_eq, turned]
    conv_lhs => rw [←roll_lining h, gap_roll]

lemma turned_one : turned n v c (1 : Change I (Bath p (a.collar t))) = canvas p n t a v c :=
  roll_one _

lemma echo_one :
    echo n c (1 : Change I (Bath p (a.collar t))) = pot p n t c a.s := by
  rw [echo, turned_one, shadow_canvas]

lemma turned_shift (q : ℚ) {z} (h : z ∈ turned n v c M) :
    load (a.collar t) (orb p 0 q) • z ∈ turned n (v + q) c M := by
  rw [turned, mem_roll, mem_canvas] at h ⊢
  rw [mulVec_smul]
  exact fun i => cord.shift (h i) q

lemma shifted_echo (h : Safe M) {q : ℚ} (g : 0 ≤ q) :
    shadow n (turned n q c M) = qshift q (echo n c M) :=
  shadow_shift (shell_turned h le_rfl) g
    (fun _ k => by simpa using turned_shift q k)
    (fun _ k => by simpa using turned_shift (-q) k)

lemma shadow_lining : shadow n (lining p I n t a 0) = Index.inner p n I t a.s :=
  shadow_canvas

lemma shifted_lining {q : ℚ} (g : 0 ≤ q) :
    shadow n (lining p I n t a q) = qshift q (Index.inner p n I t a.s) := by
  simpa only [turned_one, echo_one, lining, Index.inner] using shifted_echo (n:=n) (c:=fun _ => 2)
    (Safe.one : Safe (1 : Change I (Bath p (a.collar t)))) g

variable {b : Aim} {d : Deck} {P : Change I (Bath p (b.collar t))}
variable (l : a.collar t ≤ d) (r : b.collar t ≤ d)

variable (n v c M P) in
def spanFee (l : a.collar t ≤ d) (r : b.collar t ≤ d) :=
  gap (bridge l r (turned n v c M) (turned n 0 c P))
    (bridge l r (lining p I n t a v) (lining p I n t b 0))

variable [Laws]

lemma spanFee_eq (h : Safe M) (k : Safe P) {q : ℚ} (g : 0 ≤ q) :
    spanFee n q c M P l r = joint t a.s b.s q (echo n c M) (echo n c P) := by
  rw [spanFee, joint, ←bridge_gap l r (shell_turned h (Rat.cast_nonneg.mpr g))
    (shell_turned k le_rfl), shifted_echo h g, shifted_lining g, shadow_lining]
  rfl

lemma swap_fee [API] (h : Safe M) (k : Safe P) {J : ℝ} (hj : 0 ≤ J)
    (f : ∀ q : ℝ, spanFee (p:=p) n q c 1 1 l r ≤ spanFee n q c M P l r + ENNReal.ofReal J) :
    Swap t c a.s b.s (echo n c M) (echo n c P) J := by
  refine (echo_spin h).swap (echo_spin k) hj ?_
  intro q g
  specialize f q
  rwa [spanFee_eq l r Safe.one Safe.one g.le, spanFee_eq l r h k g.le, echo_one, echo_one] at f

/-- No node: common rotation on the full annulus. -/
theorem swap_free [API] (h : Safe M) (k : Safe P) (G : Change I (Bath p d))
    (e : cross (pour l) G = M) (f : cross (pour r) G = P) :
    Swap t c a.s b.s (echo n c M) (echo n c P) 0 := by
  apply swap_fee l r h k le_rfl
  intro q
  rw [spanFee, turned_one, turned_one, ←gap_roll G,
    bridge, bridge, roll_inf, roll_inf, roll_hub, roll_hub, roll_hub, roll_hub, e, f,
    roll_lining h, roll_lining k, ENNReal.ofReal_zero, add_zero]
  exact le_rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle
