module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Broadcast

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter _root_.Topology

lemma by_series {X Y I : Type*} [NormedAddCommGroup X]
    {q : Y → X} (d : DenseRange q) {u : Filter I} {f : X → ℂ} (cf : Continuous f)
    {g : I → X → ℂ} (add : ∀ i x y, g i (x - y) = g i x - g i y)
    (t : ∀ y, Tendsto (fun i => g i (q y)) u (𝓝 (f (q y))))
    {b : I → ℝ} {B : ℝ} (h : Tendsto b u (𝓝 B))
    (e : ∀ i z, ‖g i z‖ ≤ b i * ‖z‖) (x) :
    Tendsto (fun i => g i x) u (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let err z := B * ‖x-z‖ + dist (f z) (f x)
  have ce : Continuous err :=
    (continuous_const.mul (continuous_const.sub continuous_id).norm).add
      (cf.dist continuous_const)
  obtain ⟨y,hy⟩ := d.exists_mem_open (s := {z | err z < ε})
    (isOpen_lt ce continuous_const) ⟨x,by simpa [err]⟩
  have lim := (h.mul_const ‖x - q y‖).add ((t y).dist (tendsto_const_nhds (x := f x)))
  filter_upwards [lim.eventually (gt_mem_nhds hy)] with i hi
  apply (dist_triangle _ (g i (q y)) _).trans_lt
  rw [dist_eq_norm, ← add]
  exact lt_of_le_of_lt (add_le_add_left (e i _) _) hi

namespace Wall.WT
open Lab Film AG Space _root_.Filter Euler Ordnance ChartBook
open scoped CoeffNorm
variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
  {σ τ : Type} [Finite σ] [Finite τ]
  {d : Dial S σ} {b : B.ChartBook τ} {f : Chord A σ B τ}
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [ReelBase R] [ReelLegend R]
  {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
  [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
  {p : Freight (A.alcove d) b f} {C : Canvas A.D}
  {F : Matinee b}


namespace Channel
variable [ChowPointAPI R.k] [ProperCancel (Space R.k)] [R.Valid]
    (h : Channel p i j e)
    (room : Chamber A d i j e ((charged R).sign A d i j e))
    {M : Matinee (A.alcove d)} {G : ℕ → Matinee b}
    (v : M.Valid) (w : ∀ n, (G n).Valid)
    {k : ℝ} (pan : Matinee.Pan f.call f.width k M G)
    {D : ℕ} (deg : ∀ n, (G n).dim = D)
    (mass : ∀ ⦃z⦄, z ∈ (orthant σ).ctube →
      ∃ c : ℝ, Tendsto (fun n => (G n).mass (Route.ofRat f.width z))
        UFrame.omega.f (𝓝 c))
    (C) {a : ℕ}

section
variable
    (Φ : ℕ → MarkCH C.rep (S.profile i).word →ₗ[ℂ] MvPolynomial τ ℂ)
    (safe : (Route.ofRat f.width).Safe (orthant σ) (orthant τ))
    (small : ∀ {a : ℕ} (W : Input S i a),
      ∃ (t : RateTag) (r K : ℝ), ∀ {Z x l m s},
        Box (orthant τ) (rx f.width 1) r Z x l m s → ∀ n z,
        ‖runeAt x l (Φ n (MarkCH.inject C.rep W z))‖ ≤
          K * (rateCap t l.length (G n).dim r m s * (G n).mass Z) * ‖z‖)
    (degree : ∀ n z, (Φ n z).totalDegree ≤ (G n).dim)
    (step : ∀ {a : ℕ} (W : Input S i a) y,
      Tendsto (fun n => watch (.ofRat f.width)
        (Φ n (MarkCH.inject C.rep W (C.embark y))))
          UFrame.omega.f (𝓝 ((k : ℂ) • feature C ((charged R).sign A d i j e) M
            (MarkCH.inject C.rep W (C.embark y)))))
include room v deg mass safe small degree step

theorem pan_rune (W : Input S i a) (l z) :
    Tendsto (fun n => runeAt 0 l (watch (.ofRat f.width)
      (Φ n (MarkCH.inject C.rep W z)))) UFrame.omega.f
      (𝓝 (runeAt 0 l ((k : ℂ) • feature C ((charged R).sign A d i j e) M
        (MarkCH.inject C.rep W z)))) := by
  obtain ⟨t,r,K,E⟩ := small W
  obtain ⟨Z,m,s,bx⟩ := box_for (orthant σ) 1 r 0 l
  have lx := bx.map safe (by simp)
  obtain ⟨c,mc⟩ := mass bx.ok
  refine by_series C.embark_dense (f := fun z => runeAt 0 l ((k : ℂ) •
    feature C ((charged R).sign A d i j e) M (MarkCH.inject C.rep W z)))
    (g := fun n z => runeAt 0 l (watch (.ofRat f.width)
      (Φ n (MarkCH.inject C.rep W z))))
    ?_ (by intros; simp) ?_
    ((mc.const_mul (rateCap t l.length D r m s)).const_mul K) ?_ z
  · simp_rw [map_smul]
    have c : Continuous (fun z => runeAt 0 l (feature C ((charged R).sign A d i j e) M (MarkCH.inject C.rep W z))) :=
      continuous_iff_continuousAt.mpr fun _ =>
        tendsto_linear_degree (A := runeAt 0 l) (L := fun _ => runeAt 0 l)
          (.of_forall fun _ => feature_degree ..)
          ((room.feature_continuous C v W).tendsto _) (fun _ => tendsto_const_nhds)
    exact c.const_smul (k : ℂ)
  · intro y
    refine tendsto_linear_degree (d := D) (A := runeAt 0 l) (L := fun _ => runeAt 0 l)
      (.of_forall fun n => (watch_degree ..).trans ((degree ..).trans (deg n).le))
      ?_ (fun _ => tendsto_const_nhds)
    exact step W y
  · intro n z
    rw [runeAt_watch]
    simpa only [List.length_map,deg] using E lx n z


theorem pan_series (z) :
    Tendsto (fun n => watch (.ofRat f.width) (Φ n z))
      UFrame.omega.f
      (𝓝 ((k : ℂ) • feature C ((charged R).sign A d i j e) M z)) := by
  let P : Submodule ℂ (MarkCH C.rep (S.profile i).word) := {
    carrier := {z | Tendsto (fun n => watch (.ofRat f.width) (Φ n z))
      UFrame.omega.f
      (𝓝 ((k : ℂ) • feature C ((charged R).sign A d i j e) M z))}
    zero_mem' := by simp
    add_mem' := by
      intro a b x y
      simpa only [Set.mem_ofPred_eq,map_add,smul_add] using Tendsto.add x y
    smul_mem' := by
      intro c x hx
      simp only [Set.mem_ofPred_eq,map_smul]
      rw [smul_comm (k : ℂ)]
      exact Tendsto.const_smul hx c }
  suffices P.mkQ = 0 from (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun this z)
  apply MarkCH.inject_ext
  intro a W y
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  let goal := (k : ℂ) • feature C ((charged R).sign A d i j e) M (MarkCH.inject C.rep W y)
  change Tendsto _ _ (𝓝 goal)
  have m : goal.totalDegree ≤ max M.dim D :=
    (MvPolynomial.totalDegree_smul_le ..).trans ((feature_degree ..).trans (le_max_left ..))
  rw [← runes m]
  refine tendsto_spool ?_ (fun l => pan_rune C (f := f) room v deg mass Φ
    safe small degree step W l y)
  exact Eventually.of_forall fun n => (watch_degree ..).trans
    ((degree ..).trans ((deg n).le.trans (le_max_right ..)))

end

include h room v pan deg mass

/-- Restrict the joint continuous movie horizontally to the
earlier widths. In an arithmetic comparison it recovers the
earlier earning, with the given real factor. -/
theorem pan_feature (z) :
    Tendsto (fun n => watch (.ofRat f.width) (broadcast p i j e C (w n) z))
      UFrame.omega.f
      (𝓝 ((k : ℂ) • feature C ((charged R).sign A d i j e) M z)) := by
  refine pan_series C (f := f) room v deg mass _ h.safe ?_
    (fun _ _ => broadcast_degree ..) ?_ z
  · intro _ W
    obtain ⟨u⟩ := h.compact.plans W
    obtain ⟨t,r,K,jt,pr,-,rt⟩ := h.compact.rate u
    exact ⟨t,r,K,fun bx n => h.estimate C (w n) W u jt pr rt bx⟩
  · intro _ W y
    have s n := h.step C (w n) W y
    rw [← h.compact.feature_step h.sa room v, show (fun n => watch (.ofRat f.width)
      (broadcast p i j e C (w n) (MarkCH.inject C.rep W (C.embark y)))) = _ from
      funext fun n => congrArg _ (s n)]
    exact pan.redeem v w h.sa h.sb h.pg (h.compact.purse _) (h.compact.shipped h.sa h.pg _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Channel
