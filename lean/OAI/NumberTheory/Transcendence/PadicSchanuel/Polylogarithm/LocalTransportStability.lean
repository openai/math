module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.DiskTransport

/-!
# Local stability of polylogarithmic transport

A successful excursion disk supplies return labels that persist for nearby
markings. This follows from analytic families of logarithms and locally
constant winding numbers. Compactness then gives a finite common family.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape

open Metric Filter Topology

namespace HorizontalDisc
local notation "τ" => tatePeriod
local notation "D" => closedBall (0 : ℂ) 1
open Real (exp)

lemma uniformize {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Preorder I] [IsDirectedOrder I] [Nonempty I] {K : Set Y} (hc : IsCompact K) (x : X)
    (P : I → X × Y → Prop) (hm : Monotone P)
    (h : ∀ y ∈ K, ∃ i, ∀ᶠ p in 𝓝 (x,y), P i p) :
    ∃ i, ∀ᶠ x' in 𝓝 x, ∀ y ∈ K, P i (x',y) := by
  let S i := interior {p | P i p}
  have hcvr : ({x} : Set X) ×ˢ K ⊆ ⋃ i, S i := by
    rintro ⟨x',y⟩ ⟨hx, hy⟩
    obtain rfl : x' = x := hx
    obtain ⟨i,hi⟩ := h y hy
    exact Set.mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr hi⟩
  have hd : Monotone S := fun _ _ h => interior_mono (fun p => hm h p)
  obtain ⟨i,hi⟩ := (isCompact_singleton.prod hc).elim_directed_cover
    S (fun _ => isOpen_interior) hcvr hd.directed_le
  exact ⟨i, hc.eventually_forall_of_forall_eventually fun _ hy =>
    mem_interior_iff_mem_nhds.mp (hi ⟨rfl, hy⟩)⟩

lemma turns_exists (z : ℂ) : ∃ n : ℤ, z = Complex.log (spin z) / τ + n :=
  spin_eq.mp (spin_log (spin_ne z)).symm

def turns (z : ℂ) : ℤ := (turns_exists z).choose

lemma turns_spec (z : ℂ) : z = Complex.log (spin z) / τ + turns z :=
  (turns_exists z).choose_spec

lemma cont_turns {z} (h : spin z ∈ Complex.slitPlane) : ContinuousAt turns z := by
  rw [Complex.isometry_intCast.isEmbedding.isInducing.continuousAt_iff]
  rw [show Int.cast (R := ℂ) ∘ turns = fun z => z - Complex.log (spin z) / τ from
    funext fun w => (sub_eq_iff_eq_add'.mpr (turns_spec w)).symm]
  fun_prop

variable {s : Shape} {c : s.Code} {i : s.Q} {N : ℕ}

lemma turns_coordinateLog {x v : s.Q → ℂ} (h : EqOutside i v x) :
    v = coordinateLog i x (spin (v i)) + Pi.single i (turns (v i - x i) : ℂ) := by
  funext j
  by_cases hj : j = i
  · subst j
    simpa [coordinateLog, spin_sub, add_assoc] using (sub_eq_iff_eq_add'.mp (turns_spec (v i - x i)))
  rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero, coordinateLog_still hj]
  exact h j hj

lemma turns_principalSheetLog {z w : ℂ} {b : ZMod N} (h : spin w = sheetFactor z b) :
    w = principalSheetLog z b + turns w := by
  rw [principalSheetLog, ← h]
  exact turns_spec w

lemma a_mem (a : s.Sheet c i (ZMod N)) : a.1.val ∈ s.support c :=
  (s.mem_active.mp a.1.property).1

variable [NeZero N] {ε H : ℝ} {E : ℕ}

/-! ### At one nominal query -/

abbrev Query (s : Shape) := ((s.Q → ℂ) × (s.Q → ℂ)) × ℂ

variable (c i N ε H E)

structure NominalReturnDisk (x y : s.Q → ℂ) (z : ℂ) where
  hpos : 0 < H
  hx : s.EndpointTube c i H E x
  hy : s.EndpointTube c i H E y
  hxy : EqOutside i x y
  hz : dist z (spin (y i)) ≤ exp (-2*H)
  ℓ : ℂ → s.Q → ℂ
  W : ℂ → s.SheetLogFamily N
  diskWitness : s.DiskWitness c i ε H E x y z ℓ W

variable {c i N ε H E} {x y : s.Q → ℂ} {z : ℂ}

namespace NominalReturnDisk

variable (r : NominalReturnDisk c i N ε H E x y z)

local notation "S" => s.Sheet c i (ZMod N)
local notation "P" => ((x,y),z)
local notation "qT" => Query s × ℂ

include r

lemma hz' : dist z (spin (y i)) ≤ exp (-H) :=
  r.hz.trans (Real.exp_le_exp.mpr (by linarith [r.hpos]))

/-- Log family. -/
def L (t : qT) :=
  r.ℓ t.2 - r.ℓ 0 + coordinateLog i t.1.1.2 t.1.2

lemma L_start (p) : r.L (p,0) = coordinateLog i p.1.2 p.2 := by simp [L]

lemma L_nom (t) : r.L (P,t) = r.ℓ t := by simp [L, r.diskWitness.start]

lemma L_along (p) {t} (ht : t ∈ D) : EqOutside i (r.L (p,t)) p.1.2 := by
  intro j hj
  rw [L, Pi.add_apply, Pi.sub_apply, coordinateLog_still hj,
    r.diskWitness.along _ ht _ hj, r.diskWitness.along 0 (by simp) _ hj, sub_self, zero_add]

lemma L_ana {t} (ht : t ∈ D) : AnalyticAt ℂ r.L (P,t) := by
  unfold L
  refine (((r.diskWitness.reg.logAna _ ht).comp analyticAt_snd).sub analyticAt_const).add ?_
  exact coordinateLog_comp_ana i (analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst))
    (analyticAt_snd.comp analyticAt_fst) (r.hz'.trans_lt r.hy.away)

/-- Relative factor. -/
def ratio (a : S) (t : qT) :=
  sheetFactor (dot a.1 (r.L t)) a.2 / spin (r.W t.2 a.1 a.2)

/-- Sheet-log family by principal log increment. -/
def Z (t : qT) (a : S) :=
  r.W t.2 a.1 a.2 + Complex.log (r.ratio a t) / τ

lemma ratio_nom {t} (ht : t ∈ D) (a : S) : r.ratio a (P,t) = 1 := by
  rw [ratio, L_nom, ← r.diskWitness.reg.spin_eq (a_mem a) _ ht, div_self (spin_ne _)]

lemma ratio_ana {t} (ht : t ∈ D) (a : S) : AnalyticAt ℂ (r.ratio a) (P,t) := by
  have ha := (r.diskWitness.reg.sheetAna _ (a_mem a) a.2 _ ht).comp (analyticAt_snd (p := (P,t)))
  exact ((sheetFactor_ana _ _).comp (dot_ana _ (r.L_ana ht))).div (spin_ana_comp ha) (spin_ne _)

lemma Z_nom {t} (ht : t ∈ D) (a : S) : r.Z (P,t) a = r.W t a.1 a.2 := by
  simp [Z, r.ratio_nom ht]

lemma Z_ana {t} (ht : t ∈ D) : AnalyticAt ℂ r.Z (P,t) := by
  rw [analyticAt_pi_iff]
  intro a
  exact ((r.diskWitness.reg.sheetAna _ (a_mem a) a.2 _ ht).comp analyticAt_snd).add
    ((r.ratio_ana ht a).clog (by simp [r.ratio_nom ht])).div_const

def HasSheetFactors (t : qT) : Prop :=
  ∀ a : S, spin (r.Z t a) = sheetFactor (dot a.1 (r.L t)) a.2

lemma foils_ev {t} (ht : t ∈ D) : ∀ᶠ u in 𝓝 (P,t), r.HasSheetFactors u := by
  refine eventually_all.mpr fun a => ?_
  filter_upwards [(r.ratio_ana ht a).continuousAt.eventually_ne
    (show _ ≠ 0 by simp [r.ratio_nom ht])] with u hu
  rw [Z, spin_add, spin_log hu, ratio, mul_div_cancel₀ _ (spin_ne _)]

/-! ### Logarithm branches at the perturbed marking

At an exit point encode the label by turns, of
`L_i - x_i` and `Z` (at active sheets). They record precisely the
jumps from the endpoint reference branches, and are locally constant
throughout the joint family where we're reading them: the exponentials
live in the slit plane. To check this on the sheet side, use the
log jump first to see the letter arguments are in the convergence zone.
-/

def off (t : qT) := dist (spin (r.L t i)) (spin (t.1.1.1 i))

def wind (t : qT) (a : S) := turns (r.Z t a)

def readout (t : qT) := (turns (r.L t i - t.1.1.1 i), r.wind t)

lemma L_label (p : Query s) (hp : EqOutside i p.1.1 p.1.2) {t} (ht : t ∈ D) :
    r.L (p,t) = coordinateLog i p.1.1 (spin (r.L (p,t) i)) + Pi.single i ((r.readout (p,t)).1 : ℂ) :=
  turns_coordinateLog fun j hj => (r.L_along p ht j hj).trans (hp j hj).symm

lemma Z_label {t : qT} (hf : r.HasSheetFactors t) (a : S) :
    r.Z t a = principalSheetLog (dot a.1 (r.L t)) a.2 + (r.readout t).2 a :=
  turns_principalSheetLog (hf a)

lemma off_cont {t} (ht : t ∈ D) : ContinuousAt r.off (P,t) := by
  have h₁ := continuousAt_pi.mp (r.L_ana ht).continuousAt i
  have h₂ : Continuous (fun u : qT => spin (u.1.1.1 i)) := by fun_prop
  unfold off; simp_rw [dist_eq_norm]
  exact ((continuous_spin.continuousAt.comp h₁).sub h₂.continuousAt).norm

lemma wind_cont {t} (ht : t ∈ D)
    (hu : ∀ a ∈ s.support c, ‖spin (dot a (r.L (P,t)))‖ < 1) :
    ContinuousAt r.wind (P,t) := by
  refine continuousAt_pi.mpr fun a => ContinuousAt.comp (cont_turns ?_)
    (continuousAt_pi.mp (r.Z_ana ht).continuousAt a)
  rw [(r.foils_ev ht).self_of_nhds a]
  exact sheetFactor_slit (hu _ (a_mem a)) _

lemma local_read {t} (ht : t ∈ D) (hn : r.off (P,t) ≤ exp (-4.25*H)) :
    ∀ᶠ u in 𝓝 (P,t), r.readout u = r.readout (P,t) := by
  suffices ContinuousAt r.readout (P,t) from (by simpa using this.tendsto)
  have hn' : r.off (P,t) ≤ exp (-H) :=
    hn.trans (Real.exp_le_exp.mpr (by linarith [r.hpos]))
  refine ContinuousAt.prodMk ?_ (r.wind_cont ht ?_)
  · refine ContinuousAt.comp (cont_turns ?_)
      ((continuousAt_pi.mp (r.L_ana ht).continuousAt i).sub (by fun_prop))
    rw [spin_sub]
    exact ratio_slit (hn'.trans_lt r.hx.away)
  · intro a ha
    rw [r.L_label P r.hxy ht, dot_add, dot_single, spin_add, spin_nat, spin_intCast,
      one_pow, mul_one]
    exact r.hx.upper _ hn' _ ha

lemma local_center : ∀ᶠ p in 𝓝 P, r.wind (p,0) = 0 := by
  have hm : (0:ℂ) ∈ D := by simp
  have hc := r.wind_cont hm (by rw [L_start]; exact r.hy.upper _ r.hz')
  have he : r.wind (P,0) = 0 := by
    funext a
    have H := r.Z_label (r.foils_ev hm).self_of_nhds a
    rw [r.Z_nom hm, r.L_nom, r.diskWitness.init _ (a_mem a)] at H
    exact (Int.cast_eq_zero (α := ℂ)).mp (add_eq_left.mp H.symm)
  have h : Tendsto (fun p => (p, (0:ℂ))) (𝓝 P) (𝓝 (P,0)) :=
    continuousAt_id.prodMk continuousAt_const
  have := hc.tendsto.comp h
  rw [he] at this
  simpa [Function.comp_def] using this

/-! ### Label at the nominal query -/

def label : s.Label c i N where
  good := {t | r.off (P,t) < exp (-4.25*H)}
  d t := (r.readout (P,t)).1
  wind t := (r.readout (P,t)).2
  loc t ht := by
    change r.off (P,t) < exp (-4.25*H) at ht
    have hm : (t : ℂ) ∈ D := by simp
    have h : Tendsto (fun u : Circle => (P,(u : ℂ))) (𝓝 t) (𝓝 (P,(t : ℂ))) :=
      continuousAt_const.prodMk continuous_subtype_val.continuousAt
    filter_upwards [h.eventually (r.local_read hm ht.le),
      h.eventually ((r.off_cont hm).eventually (gt_mem_nhds ht))]
        with _ he hg using ⟨hg, congrArg Prod.fst he, congrArg Prod.snd he⟩

lemma board : LabelCompatible r.label ε H x r.ℓ r.W where
  bad := by
    rw [show r.label.goodᶜ = {t : Circle | exp (-4.25*H) ≤
      dist (spin (r.ℓ t i)) (spin (x i))} by ext; simp [label, off, L_nom]]
    exact r.diskWitness.hit
  near t ht := by
    rw [← L_nom]
    exact lt_trans (show r.off (P,t) < _ from ht) (Real.exp_lt_exp.mpr (by linarith [r.hpos]))
  log t _ := by
    rw [← L_nom]
    exact r.L_label P r.hxy (by simp)
  principalSheetLog t _ a := by
    have hm : (t : ℂ) ∈ D := by simp
    rw [← L_nom, ← r.Z_nom hm a]
    exact r.Z_label (r.foils_ev hm).self_of_nhds a

lemma test : HasHorizontalDisk ε H E x y r.label :=
  r.diskWitness.test r.board r.hpos r.hx r.hy r.hz

/-! ### Uniform persistence

Combine locally constant turns with other strict conditions.
In `local_keep` we arrange that if the parameter t is good at
the nominal marking then the corresponding turns are preserved
at (the same parameter t and) the perturbed marking. The conclusion
is local also in t (even across the boundary), so will globalize
over the disk by compactness.
-/

def Keep (u : qT) : Prop :=
  r.off (P,u.2) < exp (-4.25*H) →
    r.off u ≤ exp (-4*H) ∧ r.readout u = r.readout (P,u.2)

lemma local_keep {t} (ht : t ∈ D) : ∀ᶠ u in 𝓝 (P,t), r.Keep u := by
  have h : Tendsto (fun u : qT => (P,u.2)) (𝓝 (P,t)) (𝓝 (P,t)) :=
    continuousAt_const.prodMk continuousAt_snd
  have hc := r.off_cont ht
  rcases le_or_gt (r.off (P,t)) (exp (-4.25*H)) with hn | hn
  · have hs := r.local_read ht hn
    have hp : r.off (P,t) < exp (-4*H) :=
      hn.trans_lt (Real.exp_lt_exp.mpr (by linarith [r.hpos]))
    filter_upwards [hs, h.eventually hs, hc.eventually (gt_mem_nhds hp)] with
      _ h₁ h₂ h₃ _ using ⟨le_of_lt h₃, h₁.trans h₂.symm⟩
  · filter_upwards [h.eventually (hc.eventually (lt_mem_nhds hn))] with
      _ h₁ h₂ using (lt_asymm h₂ h₁).elim

structure Ready (B : ℝ) (u : qT) : Prop where
  logAna : AnalyticAt ℂ r.L u
  sheetAna : AnalyticAt ℂ r.Z u
  logBound : ‖r.L u‖ ≤ B
  sheetBound : ‖r.Z u‖ ≤ B
  foils : r.HasSheetFactors u
  away : exp (-5*H) ≤ r.off u
  keep : r.Keep u

lemma uniform_ready :
    ∃ B, ∀ᶠ p in 𝓝 P, ∀ t ∈ D, r.Ready B (p,t) := by
  refine uniformize (isCompact_closedBall ..) P r.Ready ?_ ?_
  · exact fun _ _ hb _ h =>
      { h with logBound := h.logBound.trans hb, sheetBound := h.sheetBound.trans hb }
  intro t ht
  obtain ⟨B,hB⟩ := exists_gt (max ‖r.L (P,t)‖ ‖r.Z (P,t)‖)
  obtain ⟨hl,hz⟩ := max_lt_iff.mp hB
  have ho : exp (-5*H) < r.off (P,t) := by
    rw [off, L_nom]
    exact r.diskWitness.away t ht
  refine ⟨B, ?_⟩
  have la := r.L_ana ht
  have za := r.Z_ana ht
  filter_upwards [la.eventually_analyticAt, za.eventually_analyticAt,
    la.continuousAt.norm.eventually (gt_mem_nhds hl),
    za.continuousAt.norm.eventually (gt_mem_nhds hz),
    r.foils_ev ht, (r.off_cont ht).eventually (lt_mem_nhds ho), r.local_keep ht] with
      _ a b c d f g k using ⟨a, b, le_of_lt c, le_of_lt d, f, le_of_lt g, k⟩

lemma persist : ∃ B, ∀ᶠ p in 𝓝 P, EqOutside i p.1.1 p.1.2 →
    ∃ ℓ w, SheetLogDisk H B p.1.1 p.1.2 p.2 r.label ℓ w := by
  obtain ⟨B,hB⟩ := r.uniform_ready
  refine ⟨B, ?_⟩
  filter_upwards [hB, r.local_center] with p hr hc hp
  have htD (t : Circle) : (t : ℂ) ∈ D := by simp
  exact ⟨fun t => r.L (p,t), fun t => r.Z (p,t), {
    log_ana := fun _ ht => (hr _ ht).logAna.comp (analyticAt_const.prod analyticAt_id)
    principalSheetLog_ana := fun _ ht => (hr _ ht).sheetAna.comp (analyticAt_const.prod analyticAt_id)
    log_bound := fun _ ht => (hr _ ht).logBound
    principalSheetLog_bound := fun _ ht => (hr _ ht).sheetBound
    along := fun _ => r.L_along p
    sheetFactor := fun _ ht => (hr _ ht).foils
    away := fun _ ht => (hr _ ht).away
    near := fun t ht => ((hr _ (htD t)).keep ht).1
    log_start := r.L_start p
    principalSheetLog_start := fun a => by
      simpa [readout, hc] using r.Z_label (hr 0 (by simp)).foils a
    log_exit := fun t ht => by
      have he := r.L_label p hp (htD t)
      rw [((hr _ (htD t)).keep ht).2] at he
      exact he
    principalSheetLog_exit := fun t ht a => by
      have he := r.Z_label (hr _ (htD t)).foils a
      rw [((hr _ (htD t)).keep ht).2] at he
      exact he }⟩

end NominalReturnDisk

/-! ### Uniformizing also over the query disk -/

lemma uniformize_disk {X I : Type*} [TopologicalSpace X]
    [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (r : ℝ) (x : X) (q : X → ℂ) (hq : Continuous q)
    (P : I → X × ℂ → Prop) (hm : Monotone P)
    (h : ∀ z, dist z (q x) ≤ r → ∃ i, ∀ᶠ p in 𝓝 (x,z), P i p) :
    ∃ i, ∀ᶠ x' in 𝓝 x, ∀ z, dist z (q x') ≤ r → P i (x',z) := by
  let f (p : X × ℂ) := (p.1, p.2 + q p.1)
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨i,hi⟩ := uniformize (isCompact_closedBall 0 r) x (fun i p => P i (f p))
    (fun _ _ h _ => hm h _)
    (fun z hz => (h _ (by simpa [dist_eq_norm] using hz)).imp
      (fun _ h => hc.continuousAt.eventually h))
  exact ⟨i, hi.mono fun y hy z hz => by
    simpa [f] using hy (z-q y) (by simpa [dist_eq_norm] using hz)⟩

lemma tube (hx : s.EndpointTube c i H E x) : ∃ B, ∀ᶠ v in 𝓝 x, s.Tube c i N H B v := by
  let n (p : (s.Q → ℂ) × ℂ) := coordinateLog i p.1 p.2
  let U p := ∀ a ∈ s.support c, ‖spin (dot a (n p))‖ < 1
  let w p (b : s.Sheet c i (ZMod N)) := principalSheetLog (dot b.1 (n p)) b.2
  have hloc (z) (hz : dist z (spin (x i)) ≤ exp (-H)) :
      ∃ B, ∀ᶠ p in 𝓝 (x,z), U p ∧ ‖n p‖ ≤ B ∧ ‖w p‖ ≤ B := by
    have hn : AnalyticAt ℂ n (x,z) :=
      coordinateLog_comp_ana i analyticAt_fst analyticAt_snd (hz.trans_lt hx.away)
    have hu : U (x,z) := hx.upper z hz
    have hue : ∀ᶠ p in 𝓝 (x,z), U p :=
      (s.support c).eventually_all.mpr fun a ha =>
        (spin_ana_comp (dot_ana a hn)).continuousAt.norm.eventually (gt_mem_nhds (hu a ha))
    have hw : AnalyticAt ℂ w (x,z) :=
      analyticAt_pi_iff.mpr fun b =>
        (principalSheetLog_ana (hu _ (a_mem b)) b.2).comp_of_eq (dot_ana _ hn) rfl
    obtain ⟨B,hB⟩ := exists_gt (max ‖n (x,z)‖ ‖w (x,z)‖)
    obtain ⟨hnB,hwB⟩ := max_lt_iff.mp hB
    refine ⟨B, ?_⟩
    filter_upwards [hue, hn.continuousAt.norm.eventually (gt_mem_nhds hnB),
      hw.continuousAt.norm.eventually (gt_mem_nhds hwB)] with
        p h h₁ h₂ using ⟨h, le_of_lt h₁, le_of_lt h₂⟩
  have hc : Continuous (fun v : s.Q → ℂ => spin (v i)) := by fun_prop
  obtain ⟨B,hB⟩ := uniformize_disk (exp (-H)) x _ hc
    (fun B p => U p ∧ ‖n p‖ ≤ B ∧ ‖w p‖ ≤ B)
    (fun _ _ hb _ h => ⟨h.1, h.2.1.trans hb, h.2.2.trans hb⟩) hloc
  refine ⟨B, ?_⟩
  filter_upwards [hB, hc.norm.continuousAt.eventually (lt_mem_nhds hx.away)] with v hv ha
  exact ⟨ha, fun z hz => (hv z hz).1, fun z hz => (hv z hz).2.1, fun z hz b =>
    (norm_le_pi_norm (w (v,z)) b).trans (hv z hz).2.2⟩

/-- To provide a finite robust menu, it suffices to construct one
diskWitness for each query at the nominal endpoints. -/
public theorem exists_finite_menu (hH : 0 < H)
    (hx : s.EndpointTube c i H E x) (hy : s.EndpointTube c i H E y) (hxy : EqOutside i x y)
    (h : ∀ z, dist z (spin (y i)) ≤ exp (-2*H) →
      exp (-3*H) ≤ dist z (spin (x i)) →
      ∃ ℓ, ∃ W : ℂ → s.SheetLogFamily N, s.DiskWitness c i ε H E x y z ℓ W) :
    ∃ m : Finset (s.Label c i N), ReturnLabels ε H E m x y := by
  classical
  let P (k : ℝ × Finset (s.Label c i N)) (p : Query s) :=
    EqOutside i p.1.1 p.1.2 → exp (-3*H) ≤ dist p.2 (spin (p.1.1 i)) →
      ∃ L ∈ k.2, HasHorizontalDisk ε H E x y L ∧ ∃ ℓ w, SheetLogDisk H k.1 p.1.1 p.1.2 p.2 L ℓ w
  have hm : Monotone P := by
    intro k k' hle p hp ha hd
    obtain ⟨L,hL,ht,ℓ,w,hw⟩ := hp ha hd
    exact ⟨L, hle.2 hL, ht, ℓ, w, hw.mono hle.1⟩
  have hloc (z) (hz : dist z (spin (y i)) ≤ exp (-2*H)) :
      ∃ k, ∀ᶠ p in 𝓝 ((x,y),z), P k p := by
    rcases lt_or_ge (dist z (spin (x i))) (exp (-3*H)) with hd | hd
    · have hc : Continuous (fun p : Query s => dist p.2 (spin (p.1.1 i))) := by fun_prop
      refine ⟨(0, ∅), ?_⟩
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hd)] with
        p he _ hd' using (not_lt_of_ge hd' he).elim
    · obtain ⟨ℓ,W,hr⟩ := h z hz hd
      let r : NominalReturnDisk c i N ε H E x y z := ⟨hH, hx, hy, hxy, hz, ℓ, W, hr⟩
      obtain ⟨B,hB⟩ := r.persist
      exact ⟨(B,{r.label}), hB.mono fun _ hb ha _ => ⟨r.label, by simp, r.test, hb ha⟩⟩
  obtain ⟨k,hk⟩ := uniformize_disk (exp (-2*H)) (x,y) (fun v => spin (v.2 i))
    (by fun_prop) P hm hloc
  obtain ⟨B,hB⟩ := tube (N := N) hx
  obtain ⟨C,hC⟩ := tube (N := N) hy
  refine ⟨k.2.filter (HasHorizontalDisk ε H E x y), fun _ h => (Finset.mem_filter.mp h).2,
    max k.1 (max B C), ?_⟩
  filter_upwards [hk, continuousAt_fst.eventually hB, continuousAt_snd.eventually hC]
    with p hp hb hc ha
  refine ⟨ha, hb.mono (by simp), hc.mono (by simp), ?_⟩
  intro z hz hd
  obtain ⟨L,hL,ht,ℓ,w,hw⟩ := hp z hz ha hd
  exact ⟨L, Finset.mem_filter.mpr ⟨hL,ht⟩, ℓ, w, hw.mono (le_max_left ..)⟩

end HorizontalDisc

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape
