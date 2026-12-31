module

public import OAI.NumberTheory.Langlands.Search.LowerResults.LowerApi
public import OAI.NumberTheory.Langlands.Search.Tile.Schedule
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Search.Tile.Margin
import OAI.NumberTheory.Langlands.Search.Tile.Asym.Loss
import OAI.NumberTheory.Langlands.Search.Tile.AsymTarget
import OAI.NumberTheory.Langlands.UFrame.ApproxTendsto

/-!
# End of lower argument given schedule

Take tests (or trivial tests just for the size estimate) and form
meters on the base index set. Schedule and collect the finite bounds
for each fixed block count, almost everywhere in the search ultrafilter.
Since the loss ratio tends to zero, we can compare pool rank to the
limiting pot ratio at each block count, then allow block count to grow.
If size matches, the finite mesh estimate error can be made arbitrarily
small the same way.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open Filter Topology Wald

section
variable {I : Type} {l : Filter I} {m p : I → ℝ} {M e : ℕ → I → ℝ} {a : ℕ → ℝ} {z : ℝ}
  (hm : ∀ᶠ i in l, 0 < m i)
  (hM : ∀ k, 0 < k → Tendsto (fun i => M k i / m i) l (𝓝 (a k)))
  (he : ∀ k, 0 < k → Tendsto (fun i => e k i / m i) l (𝓝 0))
  (ha : Tendsto a atTop (𝓝 z))
include hm hM he ha

private lemma size_pass
    (h : ∀ k, 0 < k → ∀ᶠ i in l, M k i ≤ p i + e k i) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ i in l, z < p i / m i + ε := by
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and
    (ha.eventually (lt_mem_nhds (sub_lt_self z hp)))).exists
  have t := (hM k hk).sub (he k hk)
  rw [sub_zero] at t
  filter_upwards [hm, h k hk, t.eventually (lt_mem_nhds hk')] with i hi h1 h2
  rw [← sub_lt_iff_lt_add]
  refine lt_of_lt_of_le h2 ?_
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr h1) hi.le

private lemma mesh_pass {cost aim : I → ℝ} {c : ℝ} {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (hz : 0 < z)
    (hp : Tendsto (fun i => p i / m i) l (𝓝 z))
    (h : ∀ k, 0 < k → ∀ᶠ i in l,
      p i * (cost i - aim i) ≤ c * (|p i - M k i| + e k i) + M k i * d k)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, cost i < aim i + ε := by
  have t := ((ha.const_sub z).abs.const_mul c).add (ha.mul hd)
  rw [sub_self, abs_zero, mul_zero, mul_zero, add_zero] at t
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and
    (t.eventually (gt_mem_nhds (mul_pos hz hε)))).exists
  have v := (((hp.sub (hM k hk)).abs.add (he k hk)).const_mul c).add
    ((hM k hk).mul_const (d k))
  rw [add_zero] at v
  filter_upwards [hm, h k hk, v.eventually_lt (hp.mul_const ε) hk',
    hp.eventually (lt_mem_nhds hz)] with i hi h1 h2 h3
  rw [add_comm, ← sub_lt_iff_lt_add]
  apply lt_of_mul_lt_mul_left _ (show 0 < p i / m i from h3).le
  refine lt_of_le_of_lt ?_ h2
  change _ ≤ c * (|_ / _ - _ / _| + _ / _) + _ / _ * _
  rw [← sub_div, abs_div, abs_of_pos hi, ← add_div, ← mul_div_assoc, div_mul_eq_mul_div,
    div_mul_eq_mul_div, ← add_div]
  exact div_le_div_of_nonneg_right h1 hi.le

end

variable {I : Type} {d : Setup I} {L : I → Type}
  [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  {S : d.Ω → Type} [∀ x, CompleteLattice (S x)] [∀ x, Ranked (S x)] [∀ x, CutOK (S x)]
  {H : ∀ x, Score (L x.2) → Score (S x)}
  {G : ∀ i, Geo d.g (d.n i) (L i)}
  {F : ∀ x : d.Ω, Labels d.g (d.n x.2) → Win d.g (d.n x.2) → Score (L x.2)}

private lemma prepared
    (sched : Scheduling)
    (hG : ∀ᶠ i in d.U.f, (G i).Valid d.c)
    (he : ∀ᶠ x in d.W.f, ExtendsLift (d.cfg x).Λ (H x) (T d.g (d.n x.2) ^ 3))
    (hF : ∀ᶠ x in d.W.f, (G x.2).Fits (d.cfg x) (F x))
    (z : ℝ) {f g : ∀ i, Score (L i)} {l u : ℝ} (hlu : l < u)
    (hf : ∀ᶠ i in d.U.f, (f i).InRange l u)
    (hg : ∀ᶠ i in d.U.f, (g i).InRange l u) :
    ∃ d' : ℕ → ℝ, Tendsto d' atTop (𝓝 0) ∧
      ∀ k, 0 < k → ∀ᶠ x in d.W.f,
        Estimate (pool _ _ (H x) (F x) z) (H x) (f x.2) (g x.2) l u
          (Kits.pot (dry (d.cfg x) z k))
          (loss (dry (d.cfg x) z k) (d.cfg x) z l u) (d' k) := by
  have denPos : ∀ᶠ i in d.U.f, 0 < den (L i) := by
    obtain ⟨_,ht⟩ := (d.eventually_W.mp he).exists
    filter_upwards [ht] with i hi
    obtain ⟨_,hq,-⟩ := hi
    exact hq.den_pos
  have allM (i) : ∃ J : Meter (L i), 0 < den (L i) →
      (f i).InRange l u → (g i).InRange l u → J.Dual l u (f i) (g i) := by
    by_cases h : 0 < den (L i) ∧ (f i).InRange l u ∧ (g i).InRange l u
    · obtain ⟨J,d⟩ := Meter.exists_dual h.1 hlu h.2.1 h.2.2
      exact ⟨J,fun _ _ _ => d⟩
    · exact ⟨Classical.ofNonempty,fun p a b => (h ⟨p,a,b⟩).elim⟩
  choose J hJ using allM
  let w (i) : World d.g (d.n i) (L i) := ⟨G i,d.c⟩
  have ok : ∀ᶠ i in d.U.f, (w i).OK := by
    filter_upwards [denPos, hG] with i hp hi using ⟨hi,d.c_pos,hp⟩
  obtain ⟨s,hs,b⟩ := sched d w J (fun _ => rfl) ok
  have h := (hs.const_mul (u-l)).add (eps_lim.const_mul 2)
  rw [mul_zero, mul_zero, add_zero] at h
  refine ⟨_,h,fun k hk => ?_⟩
  filter_upwards [b k hk, he, hF, d.snd.tendsto.eventually hf, d.snd.tendsto.eventually hg,
    Asym.tolerance d l u (eps_pos k), Asym.margins d k,
    Asym.seat_space d k, Asym.quality d k (z+eps k), Asym.null_err d k hk,
    Asym.stack_pos d k]
    with x hx he hF hf hg tol mar seat qual err stack
  obtain ⟨K,t,flush,bdg⟩ := hx
  let r := K.run (d.cfg x) z
  have hr : r.Valid :=
    ⟨qual, err, fun b b' => K.var_zero b b', mar t tol.toFine flush⟩
  have : Nonempty r.Batch := by
    let : NeZero k := ⟨hk.ne'⟩
    exact ⟨(⟨0,Nat.sub_pos_of_lt qual.bins⟩, fun a => (Classical.ofNonempty,⟨0,stack a⟩))⟩
  exact t.estimate (r := r) hF he hr (z := z) rfl rfl tol seat hlu.le hf hg
    (hJ _ t.world.den_pos hf hg) bdg

public theorem lower_of_scheduling (sched : Scheduling) : LowerResults where
  lower d _ _ _ _ _ _ _ _ _ _ _ hG _ he hF := by
    constructor
    · intro z
      rw [UFrame.std_def, d.W.nearLE_cls_iff]
      have zero (L : Type) [CompleteLattice L] [Ranked L] [CutOK L] :
          (0 : Score L).InRange 0 1 :=
        ⟨le_rfl, Score.constant_mono zero_le_one⟩
      obtain ⟨_,_,b⟩ := prepared sched hG he hF z (f := fun _ => 0) (g := fun _ => 0)
        zero_lt_one (.of_forall fun _ => zero _) (.of_forall fun _ => zero _)
      intro ε hε
      exact size_pass (Asym.mass_pos d) (fun k _ => Asym.pot_lim d k z)
        (fun _ => Asym.loss_lim d z 0 1) (fraction_lim d.g z)
        (fun k hk => (b k hk).mono fun _ h => h.size) hε
    · intro z heq f g l a u hla hau hlu hf hg n hn
      obtain ⟨_,hd,b⟩ := prepared sched hG he hF z hlu hf hg
      rw [UFrame.std_def, d.W.cls_add, d.W.cls_add, d.W.nearLE_cls_iff]
      intro ε hε
      exact mesh_pass (Asym.mass_pos d) (fun k _ => Asym.pot_lim d k z)
        (fun _ => Asym.loss_lim d z l u) (fraction_lim d.g z) (c := u-l)
        hd (Real.exp_pos _) (d.W.near_std_iff.mp heq)
        (fun k hk => (b k hk).mono fun _ h => h.mesh a hla hau n hn) hε

end OAI.NumberTheory.Langlands.Search.Tile
