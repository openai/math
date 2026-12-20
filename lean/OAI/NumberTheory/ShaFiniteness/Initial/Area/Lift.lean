module

public import OAI.NumberTheory.ShaFiniteness.Initial.Area.Boost
public import OAI.NumberTheory.ShaFiniteness.FS.Quote
public import OAI.NumberTheory.ShaFiniteness.FS.Charged

/-!
# Rate lift calculus at vanishing relative error

For fixed ambient W, apply Quote on the charged auxiliary slot, taking
limits in the filter of short low-frequency slots. The property `Lift`
at time `t` says every (slightly lowered) asking slope is available for
a bundle containing all evaluations, with arbitrarily small scaled error
relative to width. It is finitely additive in the weak form required
here (stable under finite joins).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Area

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {D : Script} {S : Square D} [TapeTheory]

namespace Trial
open WC Stage.Obj

variable (T : Trial S)

def Lift (W t : ℝ) {w} (X : (S.V w).obj.Cut) : Prop :=
  ∀ r, r < w-t → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ s in T.low W, ∃ Y, (S.ev s w).map X ≤ Y ∧
      (T.charged s w).Quote Y (r / s.val.a) (ε * s.val.width / s.val.a)

lemma lift_bot (W t w) : T.Lift W t (⊥ : (S.V w).obj.Cut) :=
  fun _ _ _ h => Eventually.of_forall fun s =>
    ⟨⊥, by simp, ((T.charged s w).quote_bot _).mono_err
      (div_nonneg (mul_nonneg h.le s.val.width_pos.le) s.val.pos.le)⟩

lemma lift_solutions (W t) : T.Lift W t (T.solutions t) :=
  fun _ hr _ h => Eventually.of_forall fun s =>
    ⟨_, le_rfl, ((T.ready.quote_sol s t).mono
      (div_nonpos_of_nonpos_of_nonneg (by linarith) s.val.pos.le)).mono_err
        (div_nonneg (mul_nonneg h.le s.val.width_pos.le) s.val.pos.le)⟩

lemma lift_zeroes (W w) (hw : 0 ≤ w) : T.Lift W (w-T.mu) (T.zeroes w) := by
  intro r hr ε hε
  rw [sub_sub_cancel] at hr
  have he := (needle_scaled T.showData.all W).const_mul (T.sourceDebt w)
  rw [mul_zero] at he
  filter_upwards [T.quote_zeroes W hw,
    (needle_coupon T.test.val T.showData.all W T.pnt).eventually (le_mem_nhds hr),
    he.eventually (ge_mem_nhds hε)] with s hq hc he
  refine ⟨_, le_rfl, (hq.mono ((div_le_iff₀' s.val.pos).mpr hc)).mono_err ?_⟩
  rwa [le_div_iff₀ s.val.pos, ← div_le_iff₀ s.val.width_pos,mul_div_assoc]

variable {T} {W t w : ℝ} {X Y : (S.V w).obj.Cut}

lemma Lift.down (h : T.Lift W t Y) (hle : X ≤ Y) : T.Lift W t X := by
  intro r hr ε hε
  filter_upwards [h r hr ε hε] with s hs
  obtain ⟨Z,hz,q⟩ := hs
  exact ⟨Z,((S.ev s w).map_mono hle).trans hz,q⟩

lemma Lift.sup (h : T.Lift W t X) (k : T.Lift W t Y) : T.Lift W t (X ⊔ Y) := by
  intro r hr ε hε
  filter_upwards [h r hr _ (half_pos hε), k r hr _ (half_pos hε)] with s hx hy
  obtain ⟨A,ha,p⟩ := hx
  obtain ⟨B,hb,q⟩ := hy
  rw [Hom.map_sup]
  exact ⟨_, sup_le_sup ha hb,(p.sup_err q).mono_err (le_of_eq (by ring))⟩

lemma Lift.iSup {ι : Type*} [Fintype ι] {F : ι → (S.V w).obj.Cut}
    (h : ∀ i, T.Lift W t (F i)) : T.Lift W t (⨆ i, F i) := by
  classical
  suffices ∀ s : Finset ι, T.Lift W t (⨆ i ∈ s, F i) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using T.lift_bot W t w
  | @insert i s _ ih =>
    rw [Finset.iSup_insert]
    exact (h i).sup ih

open OAI.NumberTheory.RankCircuits.Square (Stamp)

lemma lo_lim (T : Trial S) (W) (q) {d} (hd : 0 ≤ d) :
    Tendsto (fun s : S.menu => s.val.a * s.val.lo q d) (T.low W) (𝓝 d) := by
  have h := ((needle_ratio T.showData.all W).mul_const d).sub
    ((needle_t T.showData.all W).mul_const (Real.log q.val))
  rw [one_mul,zero_mul,sub_zero] at h
  refine h.congr (fun s => ?_)
  rw [Stamp.lo, Stamp.err, min_eq_right
    (div_le_div_of_nonneg_left hd s.val.pos s.val.lt.le)]
  rw [mul_sub, mul_div_cancel₀ _ s.val.pos.ne']
  ring

lemma Lift.pow (h : T.Lift W t X) (q) {d w'} (hd : 0 ≤ d) (he : w + d = w') :
    T.Lift W t ((S.send (D.pow q d) w w').map X) := by
  subst w'
  intro r hr ε hε
  obtain ⟨z,hz,hz'⟩ := exists_between (show r-d < w-t by linarith)
  filter_upwards [h z hz' ε hε, (T.lo_lim W q hd).eventually
    (le_mem_nhds (show r-z < d by linarith))] with s hs hd'
  obtain ⟨Y,hy,p⟩ := hs
  rw [← Hom.comp_map, S.ev_send s (D.good_pow q hd) (D.wc_pow _ hd le_rfl), Hom.comp_map]
  refine ⟨_, ((S.slot s).vert _).map_mono hy,
    ((T.ready.toCurrent.plate s).quote_pow p q d).mono ?_⟩
  rw [← sub_le_iff_le_add', ← sub_div]
  exact (div_le_iff₀' s.val.pos).mpr hd'

lemma Lift.pow_pair (h : T.Lift W t X) (p q) {c d w'} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : w + d + c = w') :
    T.Lift W t ((S.send (D.pow p c * D.pow q d) w w').map X) := by
  rw [S.send_mul (D.good_pow p hc) (D.good_pow q hd)
      (D.wc_pow _ hc he.le) (D.wc_pow _ hd le_rfl), Hom.comp_map]
  exact (h.pow q hd rfl).pow p hc he

end Trial
end OAI.NumberTheory.ShaFiniteness.Area
