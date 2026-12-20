module

public import OAI.NumberTheory.ShaFiniteness.Initial.Fuse.Split

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Square
open Filter Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open Stage Stage.Obj Tower WC WC.Bundle

variable {D : Script} {S : Square D} [TapeTheory]
variable {s : S.menu} {X Y : S.tape.Cut} {f : D.R}
variable {d w w' r : ℝ} {u : FinPlace D.K}

omit [TapeTheory] in
private theorem gap_list {C : Stage} [C.Full] {U : C.Obj} {ι : Type*}
    (X : U.Cut) (l : List ι) (K : ι → U.Cut) (c : ι → ℝ)
    (h : ∀ i ∈ l, gap X (K i) ≤ c i) :
    gap X (⨅ i ∈ l, K i) ≤ (l.map c).sum := by
  induction l with
  | nil => simp [gap_of_le le_top]
  | cons i l ih =>
    rw [show (⨅ j ∈ i::l, K j) = K i ⊓ (⨅ j ∈ l, K j) by simp [iInf_or, iInf_inf_eq]]
    simp only [List.map_cons, List.sum_cons]
    exact (gap_add_target ..).trans (add_le_add (h i (by simp))
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj))))

open OAI.NumberTheory.RankCircuits.Square (Stamp)

private theorem shell_ker (h : S.Show) (u : FinPlace D.K)
    {l : List S.menu} {a t : ℝ} (ha : 0 < a)
    (hl : Stamp.Tiles t a (a * u.1.val) (l.map Subtype.val))
    (hd : 0 < d) (ht : d < t * Real.log u.1.val) :
    ∃ r > 0, ∀ w ≥ d,
      (⨅ s ∈ l, (S.beam u s w r).ker) ≤ (S.tick u d w r).ker := by
  obtain ⟨r, hr, k⟩ := h.shell S.tape u ha hl hd ht
  refine ⟨r, hr, ?_⟩
  intro w hw x hx
  obtain ⟨x, rfl⟩ := ((S.V w).base u).cls_surj _ x
  refine Obj.Hom.mem_ker.mpr (((S.digit_spec ..).bar_cls_eq_zero ..).mpr
    (k w hw x x.2 (fun s hs => ?_)))

  have le : (⨅ s ∈ l, (S.beam u s w r).ker) ≤ (S.beam u s w r).ker :=
    iInf₂_le s hs
  exact ((S.still_spec s w u).bar_cls_eq_zero r x).mp (Obj.Hom.mem_ker.mp (le hx))

private theorem shoot_imitate (hu : D.Separates u)
    (hf : f.Good D.n) (hw : w + f.cost D.n ≤ w') {σ}
    (he : (S.pr_spec hu s σ).bar r = (S.lifted_spec hu s hf).bar r) (hr : 0 ≤ r) :
    S.shoot u s w' r ((S.send f w w').map (S.tape.sat X w)) ≤
      (S.still s).trace u r ((S.slot s).branch σ (S.pic s X)) := by
  have e : (S.beam u s w' r).comp ((S.send_spec hf hw u).bar r)
      = ((S.pr_spec hu s σ).bar r).comp (S.beam u s w r) := by
    rw [he, beam, beam, ← Spec.bar_comp, ← Spec.bar_comp]
    exact Spec.bar_eq _ _ (S.ev_send s hf hw) _
  rw [shoot, (S.neutral w).trace_map (S.neutral w') (S.integral_send hf hw)
    (S.send_spec hf hw u) (S.tape.neutral_sat X w) hr, ← Obj.Hom.comp_map, e, Obj.Hom.comp_map]
  exact (Obj.Hom.map_mono _ ((S.still_spec s w u).bar_map_le r (S.ev_le_pic ..))).trans
    ((S.pr_spec hu s σ).bar_map_le _ le_rfl)

private theorem shell_short (h : S.Show) (hu : D.Separates u) (σ)
    {l : List S.menu} {a t : ℝ} (ha : 0 < a)
    (hl : Stamp.Tiles t a (a * u.1.val) (l.map Subtype.val))
    (hx : S.tape.Small X) (hd : 0 < d) (ht : d < t * Real.log u.1.val) :
    d * (len X / D.g) ≤ (l.map fun s => len ((S.slot s).branch σ (S.pic s X))).sum := by
  obtain ⟨r, hr, hk⟩ := shell_ker h u ha hl hd ht
  obtain ⟨f, hf, hs, h1, h2, e⟩ := S.imitate hu l σ r hd.le
  have b : d * (len X / D.g) ≤
      len ((S.tape.digAct u.1 d f).map (S.tape.read u.1 d X)) := by
    rw [S.tape.len_digAct_map_read_crt hx hd.le hf hs h1 h2,
      show d * _ = 1/D.g*d*len X by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (D.one_div_g_le_weight _) hd.le) (Cut.len_nonneg _)
  refine b.trans (le_of_tendsto (continuous_len.continuousAt.tendsto.comp
    ((S.tape.digAct u.1 d f).continuous_map.continuousAt.tendsto.comp
      (S.tendsto_digit u.1 d hx))) (Eventually.of_forall fun w => ?_))
  simp only [Function.comp_apply]
  let w' := max (w + f.cost D.n) d
  have hw : w + f.cost D.n ≤ w' := le_max_left ..
  apply le_of_mul_le_mul_right _ hr

  rw [← Obj.Hom.comp_map, ← S.tape.digit_act u.1 d hf hw, Obj.Hom.comp_map,
    ← (S.V d).len_trace u hr.le, S.tick_image u d
      ((S.neutral w).map (S.neutral w') (S.integral_send hf hw) (S.tape.neutral_sat ..)) hr.le,
    Obj.Hom.len_map, ← List.sum_map_mul_right]
  refine (gap_anti_right _ (hk w' (le_max_right ..))).trans (gap_list _ _ _ _ ?_)
  intro s hls
  rw [← Obj.Hom.len_map, ← (S.still s).len_trace u hr.le]
  exact len_mono (shoot_imitate hu hf hw (e s hls) hr.le)

theorem Show.period (h : S.Show) (hu : D.Separates u) (σ)
    {l : List S.menu} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hl : Stamp.Tiles t a (a * u.1.val) (l.map Subtype.val))
    (hx : S.tape.Small X) :
    t * Real.log u.1.val * (len X / D.g) ≤
      (l.map fun s => len ((S.slot s).branch σ (S.pic s X))).sum := by
  have pos : 0 < t * Real.log u.1.val :=
    mul_pos ht (Real.log_pos (by exact_mod_cast u.1.prop.one_lt))
  exact le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _))
    (mem_of_superset (Ioo_mem_nhdsLT pos) (fun _ hz => shell_short h hu σ ha hl hx hz.1 hz.2))

end OAI.NumberTheory.ShaFiniteness.Square
