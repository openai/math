module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Wires
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Length.Integral
import OAI.NumberTheory.Langlands.DepthCuts
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Cost of a rectangle

The small error from the left coupon pays for its contribution across
the right price through a thin flat quotient only, and vice versa. We
use profile monotonicity on the subobject of the thin quotient; it
needn't be flat.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic

open CategoryTheory.Langlands
open Depths
open scoped Ac

variable {C : Ac} [Abel C] [Measured C] [TauDepth C] {X : C} {W : ℝ}

omit [TauDepth C] in
lemma gap_kernel {Y : C} (E : Sb X) (f : Mor X Y) :
    gap E f.ker = rk (f.push E) := by
  rw [← Mor.pull_bot, ← Mor.gap_gc, gap, inf_bot_eq, Sb.rk_bot, sub_zero]

lemma gap_sub (E A : Sb X) (hx : Killed W X) {F : AF C C} (fe : F.RightExact) {r : ℝ}
    (cost : ∀ Y, Killed W Y → len _ (F Y) ≤ len _ Y * r) :
    gap (F.sub E) (F.sub A) ≤ gap E A * r := by
  have : gap E A = rk (A.proj.push E) := by rw [← gap_kernel, Sb.ker_proj]
  rw [fe.sub_eq_ker_proj A, gap_kernel, ← fe.sub_push, this]
  exact le_trans ((len _).rk_le_src (F.map (A.proj.push E).incl)) (cost _ ((hx.quot A).sub _))

variable [SemTensor C] [ProfileTensor C] {Y : C}

lemma cost_tensor (hx : Killed W X) (hy : Killed W Y) :
    len _ (X ⊗ₒ Y) ≤ len _ X * (len _).profile Y 0 := by
  have h : Killed W (X ⊗ₒ Y) := by
    change D _ _ = ⊥
    rw [← top_tensor_D, hy.D_eq, Sb.tensor_bot]
  rw [← (len _).integral_profile_total h, ← (len _).integral_profile_total hx,
    ← MeasureTheory.integral_mul_const]
  refine MeasureTheory.integral_mono ((len _).integrableOn_profile h)
    (((len _).integrableOn_profile hx).integrable.mul_const _) ?_
  intro t
  rw [ProfileTensor.profile_tensor]
  exact mul_le_mul_of_nonneg_left ((len _).profile_le_initial Y t) ((len _).profile_nonneg ..)

lemma gap_tensor (E A : Sb X) (F : Sb Y) (hx : Killed W X) (hy : Killed W Y) :
    gap (E.tensor F) (A.tensor F) ≤ gap E A * (len _).profile Y 0 := by
  rw [Sb.tensor_eq_push_right, Sb.tensor_eq_push_right]
  refine ((X ◁ₐ F.incl).gap_push ..).trans (gap_sub E A hx (tRight_rightExact _) (fun Z hz => ?_))
  exact (cost_tensor hz (hy.sub F)).trans (mul_le_mul_of_nonneg_left
    ((len _).profile_monic F.incl_monic _) ((len _).nonneg _))

lemma toll_left (E A : Sb X) (F S : Sb Y) (hx : Killed W X) (hy : Killed W Y) :
    gap (E.tensor F) (A.tensor F ⊔ (⊤ : Sb X).tensor S) ≤
      gap E A * (len _).profile S.quot 0 := by
  have ker : (⊤ : Sb X).tensor S = (aid _ ⊗ₐ S.proj).ker := by
    rw [Sb.top_tensor]
    exact (tLeft_rightExact X).sub_eq_ker_proj S
  rw [ker, ← Mor.pull_push, ← Mor.gap_gc, Sb.push_tensor, Sb.push_tensor,
    Mor.aid_push, Mor.aid_push]
  exact gap_tensor _ _ _ hx (hy.quot S)

lemma toll_right (A S : Sb X) (F B : Sb Y) (hx : Killed W X) (hy : Killed W Y) :
    gap (A.tensor F) (A.tensor B ⊔ S.tensor (⊤ : Sb Y)) ≤
      gap F B * (len _).profile S.quot 0 := by
  rw [← Sb.braid_push_tensor F, ← Sb.braid_push_tensor B,
    ← Sb.braid_push_tensor (⊤ : Sb Y), ← Mor.push_sup]
  exact ((tBraid ..).hom.gap_push ..).trans (toll_left _ _ _ _ hy hx)

omit [TauDepth C] [SemTensor C] [ProfileTensor C] in
lemma debt_triangle (x y z k : Sb X) (hk : k ≤ z) :
    gap x z ≤ gap x (y ⊔ k) + gap y z := by
  have e : gap (y ⊔ k) z = gap y z := by
    rw [gap_eq, sup_assoc, sup_eq_right.mpr hk, gap_eq]
  simpa only [e] using gap_triangle x (y ⊔ k) z

lemma toll (E X₀ : Sb X) (F Y₀ : Sb Y) {Z : C} (Z₀ : Sb Z)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ a + b)
    (m : Mor (X ⊗ₒ Y) Z)
    (mx : m.push (X₀.tensor ⊤) ≤ Z₀)
    (my : m.push ((⊤ : Sb X).tensor Y₀) ≤ Z₀)
    (hx : Killed W X) (hy : Killed W Y) :
    gap (m.push (E.tensor F)) (Z₀ ⊔ D c _) ≤
      gap E (X₀ ⊔ D a _) * (len _).profile Y₀.quot 0 +
      gap F (Y₀ ⊔ D b _) * (len _).profile X₀.quot 0 := by
  let T := m.pull (Z₀ ⊔ D c _)
  have kx : X₀.tensor ⊤ ≤ T := (m.gc ..).mp (mx.trans le_sup_left)
  have ky : (⊤ : Sb X).tensor Y₀ ≤ T := (m.gc ..).mp (my.trans le_sup_left)
  let A := X₀ ⊔ D a _
  let B := Y₀ ⊔ D b _
  have ab : A.tensor B ≤ T := by
    rw [Sb.sup_tensor, Sb.tensor_sup (D a _), D_tensor_D _ _ ha hb]
    refine sup_le ((Sb.tensor_mono le_rfl le_top).trans kx) (sup_le
      ((Sb.tensor_mono le_top le_rfl).trans ky) ?_)
    apply (D_anti hc _).trans
    exact le_trans (show D _ _ ≤ m.pull (D c _) from sends_D c m) (m.pull_mono le_sup_right)
  rw [Mor.gap_gc]
  refine (debt_triangle _ (A.tensor F) _ _ ky).trans
    (add_le_add (toll_left _ _ _ _ hx hy) ((gap_anti_right (sup_le ab kx) _).trans ?_))
  exact toll_right _ _ _ _ hx hy

open Mirror

lemma toll_rect {g : Gear} {X Y Z : g.N} (E A : g.c.Cut X) (F B : g.c.Cut Y) (D₀ : g.c.Cut Z)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ a + b) (m : Mor (X ⊗ₒ Y) Z)
    (mx : g.c.Leads (g.g.rect A ⊤) m D₀) (my : g.c.Leads (g.g.rect ⊤ B) m D₀) :
    gap (g.c.map m (g.g.rect E F)) (D₀ ⊔ D c _) ≤
      gap E (A ⊔ D a _) * (len _).profile B.quot 0 +
      gap F (B ⊔ D b _) * (len _).profile A.quot 0 := by
  unfold Palet.map Gadget.rect Gadget.rectangle
  rw [← Mor.seq_push]
  refine toll _ _ _ _ _ ha hb hc _ ?_ ?_ (g.g.killed _) (g.g.killed _)
  · rw [Mor.seq_push]; exact mx
  · rw [Mor.seq_push]; exact my

end OAI.NumberTheory.Langlands.LatticeModifications.Epic
