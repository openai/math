module
public import OAI.NumberTheory.ShaFiniteness.Jets.Dual

/-!
## Uniform local column bounds

The cost covers geometric constants, `d` and `1/d`, the nonzero Abel obstruction,
and the distance from the poles at the requested argument. Coefficient growth
is exponential only in jet orders; no loss scales with the number of points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Packet

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC FF Filter

variable {E : Geo} {w : World} {d j : ℕ} [NeZero d]
  {H : Packet E d j} {P Q : Pt} {M : ℝ}

structure Budget (H : Packet E d j) (w : World) (P : Pt) (M : ℝ) : Prop where
  slack : E.slack w ≤ M
  loss : w.loss d ≤ M
  inv : 1 ≤ w.v (d:ℂ) * M
  alpha : 1 ≤ E.rho w H.α * M
  site : 1 ≤ E.rho w (H.b + d • P) * M

namespace Budget

lemma one (h : H.Budget w P M) : 1 ≤ M := (E.one_le_slack w).trans h.slack

lemma clear (h : H.Budget w P M) : H.Clear P := by
  unfold Clear; mist only [h.site]

lemma mono (h : H.Budget w P M) {N} (hle : M ≤ N) : H.Budget w P N :=
  ⟨h.slack.trans hle, h.loss.trans hle, by mist only [h.inv,hle],
    by mist only [h.alpha,hle], by mist only [h.site,hle]⟩

lemma grid (h : H.Budget w P M) (t : Grid d) : H.Budget w (P+t.val) M :=
  { h with site := by simpa [smul_add, t.val_killed] using h.site }

lemma near (h : H.Budget w P M) (hq : E.rho w (Q-P) * M ^ 4 < 1) :
    H.Budget w Q (M ^ 2) := by
  refine { h.mono (show M ≤ M ^ 2 by mist only [h.one]) with site := ?_ }
  have s := h.site
  rw [show H.b + d • P = H.b + d • Q - d • (Q-P) by rw [smul_sub]; abel] at s
  mist only [s,hq,h.loss,h.slack]

/-- A canonical small disk for this budget. -/
def disk (h : H.Budget w P M) : Disk E w :=
  ⟨P, (M^32)⁻¹, by mist only [h.one], by mist only [h.slack]⟩

@[simp] lemma center (h : H.Budget w P M) : h.disk.center = P := rfl
@[simp] lemma r (h : H.Budget w P M) : h.disk.r = (M^32)⁻¹ := rfl

lemma tiny (h : H.Budget w P M) : h.disk.Tiny := by
  rw [Disk.Tiny, r]; mist only [h.slack]

lemma of_mem (h : H.Budget w P M) (hq : Q ∈ h.disk) : H.Budget w Q (M^2) := by
  rw [Disk.mem_iff, center, r] at hq
  exact h.near (by mist only [hq,h.one])

end Budget

namespace Dual

private lemma raise {n k : ℕ} {x : ℝ} (hx : 0 ≤ x) (hle : x ≤ M ^ k) :
    x ^ n ≤ (M ^ n) ^ k := by
  rw [pow_right_comm]
  exact pow_le_pow_left₀ hx hle _

variable (L : H.Dual w P)

lemma reciprocal (h : H.Budget w P M) (hn : d • P ≠ 0) :
    L.c ≤ w.v (coeff L.g P) * (M ^ j) ^ 20 := by
  have hj : (L.g * param E P).Jump P 0 :=
    (L.at_target hn h.clear).mul (jump_param E P)
  suffices hb : w.v ((L.g * param E P)⁻¹.eval P) ≤ (M ^ j) ^ 20 / L.c by
    rw [eval_inv, map_inv₀] at hb
    rw [coeff]
    mist only [hb, L.pos, w.v.pos hj.eval_ne]
  have far X (hx : X ∈ h.disk) : 1 ≤ E.delta w (X-P-H.α) * M^3 := by
    rw [Disk.mem_iff, Budget.center, Budget.r] at hx
    mist only [hx,h.alpha,h.slack]
  apply h.disk.maximum _ h.disk.mem
  · filter_upwards [h.disk.near, h.disk.avoid P, L.formula.filter_mono h.disk.generic]
      with X hx hne hf
    obtain ⟨hu,_,hu'⟩ := param_local (P := P) (h.tiny.lt hx)
    rw [eval_inv, eval_mul hf.1.reg hu, map_inv₀, map_mul, hf.2]
    simp only [mul_inv, ← inv_pow, inv_div]
    have hb : (E.delta w (d • X) / E.delta w (H.b + d • X)) ^ j ≤ (M ^ j) ^ 4 := by
      apply raise (by mist only)
      mist only [(h.of_mem hx).site,h.slack]
    mist only [hb, h.slack, L.pos, far X hx, hu', le_self_pow₀ h.one H.j_pos.ne']
  · intro X hx
    rcases eq_or_ne X P with e|e
    · rw [e]; exact hj.inv.reg
    rw [mul_inv]
    have ne : X ≠ P+H.α := by
      intro eq; have := far X hx; norm_num [eq] at this
    exact (L.inv (h.of_mem hx).clear ne).times
      (param_jump (P := P) (h.tiny.lt hx) e).inv.reg

lemma localize (h : H.Budget w P M) (hm : 1 < M) (hp : 1 ≤ E.rho w P * M ^ 16) :
    (h.disk.recenter 0).Holds (L.g / pole E j) (L.c * (M ^ j) ^ 56) := by
  have ne : P ≠ 0 := by mist only [hp]
  let D := h.disk.recenter 0
  have hr X (hx : X ∈ D) : E.rho w X < (M ^ 32)⁻¹ := by
    simpa [Disk.mem_iff,D] using hx
  have far X (hx : X ∈ D) : 1 ≤ E.delta w (X-P) * M ^ 18 := by
    mist only [hr X hx,hp,h.slack]
  have hd X (hx : X ∈ D) : E.rho w X ≤ E.rho w (d • X) * M :=
    rho_nsmul h.slack h.loss h.inv (by mist only [hm,hr X hx])
  have hl X (hx : X ∈ D) (hne : X ≠ 0) : 1 ≤ w.v ((pole E j).eval X) :=
    pole_large hne (by mist only [hr X hx,h.slack]) j
  have hj X hx hne : (pole E j).Jump X 0 :=
    jump_zero_iff.mpr (w.v.pos_iff.mp (one_pos.trans_le (hl X hx hne)))
  apply D.holds_of_shell
  · intro X hx
    rcases eq_or_ne X 0 with rfl|hne
    · exact ((L.zero ne).div (jump_pole E j)).reg (by omega)
    have ne' : X ≠ P := by rintro rfl; have := far X hx; norm_num at this
    exact (L.reg ne' (by mist only [hne,hd X hx])).over (hj X hx hne)
  have hD : (M ^ 33)⁻¹ < D.r := by simp only [D,Disk.recenter_r,Budget.r]; mist only [hm]
  filter_upwards [D.near, D.far hD, D.avoid 0, L.formula.filter_mono D.generic]
    with X hx hx' hne hf
  have hx'' : (M ^ 33)⁻¹ < E.rho w X := by simpa [D] using hx'
  rw [eval_div hf.1.reg (hj X hx hne), map_div₀, hf.2]
  have hb : (E.delta w (H.b + d • X) / E.delta w (d • X)) ^ j ≤ (M ^ j) ^ 36 := by
    apply raise (by mist only)
    mist only [hd X hx,hx'',h.slack]
  mist only [hb, h.slack, L.pos, far X hx, hl X hx hne, le_self_pow₀ h.one H.j_pos.ne']

end Dual

namespace Budget

private lemma separated (h : H.Budget w P M) (hm : 1 < M)
    (hp : 1 ≤ E.rho w P * M ^ 16) (n : Fin j) :
    w.v ((H.column (0,n)).eval P) ≤ (M ^ j) ^ 150 := by
  rcases eq_or_ne (d • P) 0 with hn|hn
  · let t : Grid d := ⟨P, hn⟩
    have ne : P ≠ 0 := by mist only [hp]
    have ht : t ≠ 0 := fun e => ne (congrArg Subtype.val e)
    have hv : (H.column (0,n)).Van P j := H.column_vanish (t := t) ht
    have := H.j_pos
    rw [(hv.mono (by omega : (1:ℤ) ≤ j)).eval_eq, map_zero]
    exact pow_nonneg (pow_nonneg (by linarith) _) _
  obtain ⟨L⟩ := H.dual_exists w P
  have hb := L.estimate (h.tiny.recenter 0) rfl hn h.clear (L.localize h hm hp) n
  rw [Disk.recenter_r] at hb
  have hr : (E.slack w ^ 40 / h.disk.r) ^ j ≤ (M ^ j) ^ 72 :=
    Dual.raise (by mist only [h.disk.pos]) (by rw [r]; mist only [h.slack])
  mist only [hb,hr,one_le_pow₀ (n := j) h.one,L.reciprocal h hn,L.pos]

private lemma zero_column (h : H.Budget w P M) (hm : 1 < M) (n : Fin j) :
    w.v ((H.column (0,n)).eval P) ≤ (M ^ j) ^ 300 := by
  rcases le_or_gt 1 (E.rho w P * M ^ 16) with hp|hp
  · mist only [h.separated hm hp n, one_le_pow₀ (n := j) h.one]
  let D : Disk E w := ⟨0, (M ^ 8)⁻¹, by mist only [hm], by mist only [h.slack]⟩
  have hq X (hx : X ∈ D) : H.Budget w X (M ^ 2) := by
    have hr : E.rho w X < (M ^ 8)⁻¹ := by simpa [D,Disk.mem_iff] using hx
    exact h.near (by mist only [hp,h.slack,hr])
  have hD : P ∈ D := by
    change E.rho w (P-0) < (M ^ 8)⁻¹
    rw [sub_zero]; mist only [hp,hm]
  apply D.maximum (fun X hx => H.regular (hq X hx).clear (H.column_fits _)) hD
  have hr : (M ^ 9)⁻¹ < D.r := by change _ < (M ^ 8)⁻¹; mist only [hm]
  filter_upwards [D.near, D.far hr] with X hx hx'
  change _ < E.rho w (X-0) at hx'
  rw [sub_zero] at hx'
  have := (hq X hx).separated (by mist only [hm]) (by mist only [hm,hx']) n
  rwa [pow_right_comm M, ← pow_mul] at this

open Topology in
lemma value (h : H.Budget w P M) (i : Coord d j) :
    w.v ((H.column i).eval P) ≤ (M ^ j) ^ 300 := by
  have ht : Tendsto (fun x : ℝ => (x ^ j) ^ 300) (𝓝[>] M) (𝓝 ((M ^ j) ^ 300)) :=
    ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow _).pow _
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with x hx
  change M < x at hx
  have hb := ((h.grid (-i.1)).mono hx.le).zero_column (h.one.trans_lt hx) i.2
  simpa [← H.column_translate i] using hb

lemma column (h : H.Budget w P M) (i : Coord d j) :
    h.disk.Holds (H.column i) ((M ^ j) ^ 600) := by
  refine ⟨fun hq => H.regular (h.of_mem hq).clear (H.column_fits i), ?_⟩
  intro Q hq
  have := (h.of_mem hq).value i
  rwa [pow_right_comm M, ← pow_mul] at this

end Budget
end OAI.NumberTheory.ShaFiniteness.Jets.Packet
