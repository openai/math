module

public import OAI.NumberTheory.Langlands.Search.Upper.Chronicle
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.UFrame.ApproxTendsto
import OAI.NumberTheory.Langlands.Search.Upper.Estimates

/-!
# Normalized root profiles have bounded support

Use the two-test lower estimate in the saturated case of pool mass.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Upper
open Filter Topology Finset

variable {I : Type} {d : Setup I}
  {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  {S : d.Ω → Type} [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)] [∀ w, CutOK (S w)]
  {H : ∀ w : d.Ω, Score (L w.2) → Score (S w)}
  {b : ∀ w, S w → EReal}
  {x : ∀ w : d.Ω, Tray d.g (d.n w.2) (L w.2)}

theorem via {p : I → Prop} : (∀ᶠ w in d.W.f, p w.2) ↔ ∀ᶠ i in d.U.f, p i := by
  rw [d.eventually_W]
  simp

theorem send {p : I → Prop} (h : ∀ᶠ i in d.U.f, p i) : ∀ᶠ w in d.W.f, p w.2 := via.mpr h

variable (d H x) in
def D (f : ∀ i, Score (L i)) (z t : ℝ) := track d H x f z t / E z

namespace Chronicle

variable (c : Chronicle d H b x)
include c

theorem track_anti (f) (t : ℝ) {y z : ℝ} (h : y ≤ z) :
    track d H x f z t ≤ track d H x f y t := by
  apply le_of_tendsto_of_tendsto ((c.conditions z).track f t) ((c.conditions y).track f t)
  filter_upwards [c.pos] with w pos
  exact div_le_div_of_nonneg_right
    (rk_mono (inf_le_inf (anti_region _ _ h) le_rfl)) pos.le

private theorem renorm {f p : d.Ω → ℝ} {a z}
    (hf : Tendsto (fun w => f w / (d.cfg w).mass) d.W.f (𝓝 a))
    (hp : Tendsto (fun w => p w / (d.cfg w).mass) d.W.f (𝓝 (E z))) :
    Tendsto (fun w => f w / p w) d.W.f (𝓝 (a / E z)) := by
  refine (hf.div hp (E_pos z).ne').congr' ?_
  filter_upwards [c.pos] with w hw
  exact div_div_div_cancel_right₀ hw.ne' _ _

theorem tendsto_D (f) (z t : ℝ) :
    Tendsto (fun w =>
      rk (port d H x z w ⊓ (H w (f w.2)).ge t) / rk (port d H x z w))
      d.W.f (𝓝 (D d H x f z t)) :=
  c.renorm ((c.conditions z).track f t) (c.conditions z).size

theorem D_range (f) (z t : ℝ) : D d H x f z t ∈ Set.Icc 0 1 := by
  apply isClosed_Icc.mem_of_tendsto (c.tendsto_D f z t)
  filter_upwards [(c.conditions z).pos] with w pos
  exact ⟨div_nonneg (rk_nonneg _) pos.le,(div_le_one pos).mpr (rk_mono inf_le_left)⟩

variable {f g : ∀ i, Score (L i)}

theorem D_one (z) {a u t} (hf : ∀ᶠ i in d.U.f, (f i).InRange a u) (ht : t < a) :
    D d H x f z t = 1 := by
  apply tendsto_nhds_unique (c.tendsto_D f z t)
  have hi := send hf
  have lo := (c.conditions z).lower (f := fun w => f w.2) hi t ht
  nth_rw 1 [← sub_zero (1:ℝ)]
  refine (tendsto_const_nhds.sub lo).congr' ?_
  filter_upwards [(c.conditions z).pos] with w pos
  rw [gap, sub_div, div_self pos.ne']
  ring

end Chronicle

def rightSum (q : ℝ → ℝ) (l a : ℝ) (k : ℕ) :=
  (a-l)/k * ∑ j : Fin k, q (l + (a-l)*(j.val+1)/k)

theorem rightSum_one (q : ℝ → ℝ) (l a : ℝ) :
    rightSum q l a 1 = (a-l)*q a := by simp [rightSum]

namespace Chronicle

variable (c : Chronicle d H b x)
include c

private theorem cuts (z f l a k) :
    Tendsto (fun w => cutSum ((x w).exact (H w) z) (H w (f w.2)) l a k)
      d.W.f (𝓝 (rightSum (D d H x f z) l a k)) := by
  unfold cutSum rightSum
  refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ => ?_)
  exact c.renorm ((c.conditions z).track_exact f _) (c.conditions z).size_exact

variable {f g : ∀ i, Score (L i)}

theorem test (z) {l a u : ℝ} (hla : l ≤ a) (hau : a ≤ u) (hlu : l < u)
    (hf : ∀ᶠ i in d.U.f, (f i).InRange l u)
    (hg : ∀ᶠ i in d.U.f, (g i).InRange l u)
    {k : ℕ} (hk : 0 < k) {r}
    (hr : Tendsto (fun w => (f w.2 ⊔ g w.2).mean / den (L w.2)) d.W.f (𝓝 r)) :
    l + rightSum (D d H x f z) l a k + rightSum (D d H x g z) a u k ≤ r := by
  apply d.W.le_of_nearLE
    ((tendsto_const_nhds.add (c.cuts z f l a k)).add (c.cuts z g a u k)) hr
  have eq := d.W.near_std_iff.mpr (c.conditions z).size_exact
  exact c.input.lower.test z eq f g l a u hla hau hlu hf hg k hk

/-- With first test the constant upper bound and strike just below it,
the one-step lower estimate leaves nothing in the second tail. -/
theorem D_zero (z) {a u t} (hf : ∀ᶠ i in d.U.f, (f i).InRange a u) (ht : u < t) :
    D d H x f z t = 0 := by
  let g : ∀ i, Score (L i) := fun _ => .constant u
  have hg : ∀ᶠ i in d.U.f, (g i).InRange u u := .of_forall (fun _ => ⟨le_rfl,le_rfl⟩)
  have hr : Tendsto (fun w => (g w.2 ⊔ f w.2).mean / den (L w.2)) d.W.f (𝓝 u) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [c.input.lift, send hf] with w hw h
    dsimp [g]
    rw [sup_eq_left.mpr h.2, Score.mean_constant,mul_comm]
    exact (mul_div_cancel_right₀ _ hw.den_pos.ne').symm
  have step (y) (hy : y < u) :
      y + (t-y)*D d H x f z t ≤ u := by
    have h := c.test z (min_le_left y a) (hy.trans ht).le
      ((min_le_left y a).trans_lt (hy.trans ht))
      (hg.mono fun _ h => h.mono ((min_le_left ..).trans hy.le) ht.le)
      (hf.mono fun _ h => h.mono (min_le_right ..) ht.le) zero_lt_one hr
    rw [rightSum_one, rightSum_one, c.D_one z hg hy] at h
    linarith
  apply le_antisymm _ (c.D_range _ _ _).1
  have h : u + (t-u)*D d H x f z t ≤ u :=
    let id : Tendsto (fun y => y) (𝓝[<] u) (𝓝 u) := tendsto_id.mono_left nhdsWithin_le_nhds
    le_of_tendsto (id.add ((tendsto_const_nhds.sub id).mul tendsto_const_nhds))
      (mem_of_superset self_mem_nhdsWithin step)
  exact nonpos_of_mul_nonpos_right (by linarith) (sub_pos.mpr ht)

end Chronicle

end OAI.NumberTheory.Langlands.Search.Upper
