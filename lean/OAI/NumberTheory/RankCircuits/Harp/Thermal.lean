/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Heat
public import OAI.NumberTheory.RankCircuits.Spectral.Fuel

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Arena Harp Harp.Pattern Harp.Arc ScaleSeq
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]
variable {A I : NSA.Obj.{0}} {g : Scale}
  {X : z.Z.Pt}

/-- Oversampling in a smaller scale. -/
lemma samples (hg : g ≤ topS) (cap ε : topS.R)
    (ep : 0 < ε) (em : g.Mod ε.val⁻¹)
    (cm : g.Mod cap.val) (cp : 0 ≤ cap) :
    ∃ m : ℕˢ, g.Mod m ∧ Nonempty (HFin m) ∧ 1 < topS.res m ∧
      cap ≤ (topS.res m - 1) * ε := by
  let a := cap / ε + 2
  have p : 2 ≤ a := le_add_of_nonneg_left (div_nonneg cp ep.le)
  have am : g.Mod a.val := by unfold a; rtrop
  have v : 0 < a.val := by rtrop
  let m := hnceil a.val
  have q : a.val ≤ (m : ℝˢ) ∧ (m : ℝˢ) ≤ a.val + 1 ∧ Nonempty (HFin m) := by
    unfold m; generalize a.val = b at *
    standardize with v
    exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one v.le).le,⟨⟨0,by positivity⟩⟩⟩
  have mm : g.Mod m := by rtrop
  have t : a ≤ topS.res m := by rtrop
  exact ⟨m,mm,q.2.2,by linarith only [p,t],(div_le_iff₀ ep).mp
    (by unfold a at t; linarith only [t])⟩

lemma cooled (_hg : g ≤ topS)
    {u b n : topS.R} (np : 0 ≤ n) (nm : g.Mod n.val)
    (bound : ∀ ε : topS.R, 0 < ε → g.Mod ε.val⁻¹ →
      min u (b + 1) ≤ b + n * ε) :
    u ≤ₐ[g.v] b := by
  by_contra h
  have h1 : b < u := by rtrop
  have h2 : g.Mod (u - b).val⁻¹ := by xrtrop
  have h3 : 0 < min (u-b) 1 := lt_min (sub_pos.mpr h1) (by norm_num)
  have h4 : g.Mod (min (u-b) 1).val⁻¹ := by
    rcases min_choice (u-b) 1 with e|e <;> rw [e] <;> rtrop
  have h5 : 0 < n+1 := by positivity
  let ε := min (u-b) 1 / (n+1)
  have ep : 0 < ε := div_pos h3 h5
  have em : g.Mod ε.val⁻¹ := by unfold ε; rtrop
  have f : ε * (n+1) = min (u-b) 1 := div_mul_cancel₀ _ h5.ne'
  apply (bound ε ep em).not_gt
  apply lt_min
  · linarith only [f,min_le_left (u-b) 1,ep]
  · linarith only [f,min_le_right (u-b) 1,ep]

open IPred
variable {z}

variable {x : Book z.E I} {c : Script z.E A I}
  {r : topS.R} {d : I → topS.R}

variable [si : g.Small I] [topS.Small I] [topS.Small A] [Nonempty A]

/-- Total bill: sum of normalized noise forecasts
pays for joint leakage of the polynomial family. -/
theorem Heat.cool (h : z.Heat g X x r d)
    (sc : ∀ j, SoftInk (c j))
    (md : g.Mod (Scale.sum d).val) :
    (z.windfall X (verses x c) / r : topS.R) ≤ₐ[g.v] Scale.sum d := by
  have ld := h.legal_cost
  have sum_pos : 0 ≤ Scale.sum d := Scale.sum_nonneg ld h.nonneg
  let cap := Scale.sum d + 1
  have cp : 0 ≤ cap := by unfold cap; positivity
  have cm : g.Mod cap.val := by unfold cap; rtrop [h.top]
  have size := si.mono h.scale
  have := si.finite
  let n := topS.res (hcard I) * 2
  have hc : 0 ≤ (hcard I : ℝˢ) := by standardize; positivity
  apply cooled h.top (n:=n) (by unfold n; rtrop [si.mod,h.top])
    (by unfold n; rtrop [si.mod,h.top])
  intro ε ep em
  obtain ⟨m,mm,ne,m1,cb⟩ := samples h.top cap ε ep em cm cp
  have mh : heightS.Mod m := by trop only [mm,h.scale]
  have mj := Scale.small_hFin mm
  have := mj.mono h.top
  have := ipred_small size
  have := small_tab size (show alto.Mod m by trop only [mm,h.scale])
  have start (p : Tab I m) : z.windfall X (verses (mix x emptyP p) c) = 0 :=
    z.windfall_zero (fun j => h.gentle.transmits (dyed_verses x c p j)
      (cheap_verses (cheap_mix h.cheap mh _ _) sc size j))
  have t := fuel (fun s (p : Tab I m) => z.windfall X (verses (mix x s p) c) / r)
    (fun i => d i + 2 * ε) cap (fun i => add_nonneg (h.nonneg i) (by positivity))
    (fun p => by rw [start,zero_div])
    (fun _ _ hi _ low prev p =>
      min_le_of_left_le (h.step size sc mh m1 ep em cm cb hi low prev p))
    (iconst I ne.some) (by simp only [div_eq_mul_inv]; legal)
  rw [mix_full,Scale.sum_add, Scale.sum_const, ← mul_assoc] at t
  · exact t
  · exact ld
  · legal

end OAI.NumberTheory.RankCircuits.Archive
