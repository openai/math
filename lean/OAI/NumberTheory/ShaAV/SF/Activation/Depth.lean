module

public import OAI.NumberTheory.ShaAV.SF.Activation.Offset
public import OAI.NumberTheory.ShaFiniteness.Activation.Budget
public import OAI.NumberTheory.ShaFiniteness.Fee.Suffix

/- Modified from ShaFiniteness.Activation.Depth; see also credits in ShaFiniteness. -/

/-!
# Suffix depth

The small suffix score (Λ/L); its thresholds request the rational
thinnings already used in budgeting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

open Budget Filter Topology
variable (N : ℕ) [NeZero N]

def ledge (i : Fin (N+1)) : c.Cut := c.S.suffix c.slot (thinner c.q N i)

lemma ledge_zero : c.ledge N 0 = ⊤ := by simp [ledge,thinner]

private lemma last : thinner c.q N (Fin.last N) = some (actSlot c.q) := by
  rw [thinner, dif_pos (by simpa using NeZero.pos N)]
  congr 1
  refine OAI.NumberTheory.RankCircuits.Square.Stamp.ext rfl rfl ?_
  simp [thinSlot]

lemma ledge_last : c.ledge N (Fin.last N) = ⊥ := by
  rw [ledge, last]
  exact c.S.suffix_self c.slot

lemma ledge_anti : Antitone (c.ledge N) := by
  intro i j h
  unfold ledge
  cases hi : thinner c.q N i with
  | none => simp
  | some t =>
    let ti : c.S.menu := ⟨t, c.menu (thinner_spec _ _ _ _ hi).1⟩
    cases hj : thinner c.q N j with
    | none =>
      rw [thinner] at hi hj
      split at hi
      · rw [dif_pos ((by assumption : 0 < i.val).trans_le h)] at hj; cases hj
      · cases hi
    | some v =>
      let tj : c.S.menu := ⟨v, c.menu (thinner_spec _ _ _ _ hj).1⟩
      refine c.S.suffix_anti (show ti.val.Thin tj.val from ?_)
        (show tj.val.Thin c.slot.val from (thinner_spec _ _ _ _ hj).2)
      change t.Thin v
      unfold thinner at hi hj
      split at hi <;> cases hi
      split at hj <;> cases hj
      refine ⟨rfl, ?_⟩
      simp only [thinSlot]
      gcongr
      · exact (scale_pos _).le
      · exact h

def depth : c.Flag :=
  assemble _ (c.ledge N ∘ mark u.base N)

omit [TapeTheory] [FlagTheory] [NeZero N] in
private lemma mark_left (u : ParamV) (t : ℝ) :
    ∀ᶠ r in 𝓝[≤] t, mark u.base N r = mark u.base N t := by
  have h : Tendsto (fun r => N * u.L * r) (𝓝[≤] t) (𝓝[≤] (N * u.L * t)) :=
    (continuousWithinAt_id.const_mul _).tendsto_nhdsWithin
      (fun _ h => mul_le_mul_of_nonneg_left (show _ ≤ t from h)
        (show 0 ≤ N * u.L by have := u.L_pos; positivity))
  filter_upwards [tendsto_pure.mp ((tendsto_ceil_left_pure_ceil _).comp h)] with r hr
  exact Fin.ext (congrArg (fun i : ℤ => min N i.toNat) hr)

private lemma edge_left (t : ℝ) (ht : t ≤ 0) :
    c.ledge N (mark u.base N t) = ⊤ := by
  rw [show mark u.base N t = 0 by
    apply Fin.ext
    change min N ⌈_⌉₊ = 0
    rw [Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos
      (by have := u.L_pos; positivity) ht), Nat.min_zero], ledge_zero]

private lemma edge_right (t : ℝ) (ht : 1 / u.L < t) :
    c.ledge N (mark u.base N t) = ⊥ := by
  rw [show mark u.base N t = Fin.last N by
    apply Fin.ext
    exact min_eq_left (Nat.le_ceil _ |>.trans' (by
      rw [mul_assoc]
      exact le_mul_of_one_le_right (by positivity)
        ((div_lt_iff₀' u.L_pos).mp ht).le) |> Nat.cast_le.mp), ledge_last]

lemma cut_depth (t : ℝ) : cut (c.depth N) t = c.ledge N (mark u.base N t) := by
  refine congrFun (cut_assemble (isFil_bounded _ (fun _ _ h =>
    c.ledge_anti N (monotone_mark u.base N h)) ?_ _ _ (c.edge_left N) (c.edge_right N))) t
  intro t
  exact (tendsto_pure.mpr ((mark_left N u t).mono fun _ => congrArg (c.ledge N))).mono_right
    (pure_le_nhds _)

lemma simple_depth : Simple (c.depth N) :=
  (Set.finite_range (c.ledge N)).subset (by
    rintro _ ⟨_,rfl⟩; rw [cut_depth]; apply Set.mem_range_self)

lemma cap_depth : InCap 0 (1/u.L) (c.depth N) :=
  ⟨anchor_le_iff.mpr ((c.cut_depth N _).trans (c.edge_left _ _ le_rfl)),
    le_anchor_iff.mpr fun _ h => (c.cut_depth N _).trans (c.edge_right _ _ h)⟩

lemma stable_depth {T : d.script.Bop} (h : T.Rat) (t) :
    (c.P.act T).Stable (cut (c.depth N) t) := by
  rw [cut_depth]
  exact c.S.act_suffix _ _ h

lemma warp_depth {T : d.script.Bop} (h : T.Rat) :
    warp (c.P.act T) (c.depth N) = c.depth N :=
  warp_eq (c.stable_depth N h)

lemma unwarp_depth {T : d.script.Bop} (h : T.Rat) :
    unwarp (c.P.act T) (c.depth N) = c.depth N :=
  unwarp_eq (c.stable_depth N h)

lemma fresh_depth (w : Jets.WorkshopV d (scale c.q)) (t) :
    c.P.Fresh w.probe (cut (c.depth N) t) :=
  fun _ h _ _ => c.stable_depth N h t

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
