module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RDefs
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RMask
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RGram
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.MPoly
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.MScale
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.MMetric

noncomputable section

open Asymptotics Finset Matrix Filter Topology
open scoped Matrix.Norms.Operator

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
namespace Sector

variable {r n : Type} [Fintype r] [DecidableEq r] [DecidableEq n] [Fintype n]
  {B : Pairing n} {N : r → Mat n} {c : ℝ}

/-! ## Nonvanishing of the limiting Gram factor -/

def deg (N : r → Mat n) (I : Finset r) : ℤ := mwDegree (∑ i ∈ I, N i)

variable {ι : Type} [LinearOrder ι] {S : ι → Finset r} {s : Finset ι} {d : ι → ℤ}

def DenLimit (B : Pairing n) (N : r → Mat n) (f : Fr n) (S : ι → Finset r)
    (s : Finset ι) (d : ι → ℤ) (u : r → ℝ) (D : ℂ) : Prop :=
  ∀ {α : Type} {l : Filter α} {t : α → ι → ℝ}, Deep s t l →
    Tendsto (fun a => (mon s d (t a))⁻¹ • (f.atY N (heights S s (t a) u)).den B) l (𝓝 D)

lemma tendsto_outer {α β : Type} {f : α × β → ℂ} {g : α → ℂ} {x : ℂ}
    {l : Filter α} {m : Filter β} [m.NeBot]
    (h : Tendsto f (l ×ˢ m) (𝓝 x))
    (hi : ∀ᶠ a in l, Tendsto (fun b => f (a,b)) m (𝓝 (g a))) :
    Tendsto g l (𝓝 x) := by
  intro s hs
  obtain ⟨t,ht,htc,hts⟩ := exists_mem_nhds_isClosed_subset hs
  exact ((h.eventually_mem ht).curry.and hi).mono (fun a ha => hts (htc.mem_of_tendsto ha.2 ha.1))

omit [LinearOrder ι] in
lemma mask_compl_heights {I : Finset r} (hS : ∀ j ∈ s, S j ⊆ I) (t : ι → ℝ) (u : r → ℝ) :
    mask Iᶜ (heights S s t u) = mask Iᶜ u := by
  ext i
  by_cases hi : i ∈ I
  · simp [mask, hi]
  simp [mask, heights, hi, prod_eq_one (s := s) (f := fun j => if i ∈ S j then t j else 1)
    (fun j hj => ite_eq_right (fun h => hi (hS j hj h)))]

lemma mask_add_dil (I : Finset r) (y : r → ℝ) (b : ℝ) :
    mask Iᶜ y + mask I (b • y) = dil I b y := by
  ext i; by_cases hi : i ∈ I <;> simp [hi, mask, dil]

lemma no_zero_den_limit [RayTheorem] {f : Fr n} {u : r → ℝ}
    (hS : Antitone S) (hd : ∀ j ∈ s, d j = deg N (S j))
    (h : Orbit B N f c) (hc : 0 ≤ c) (hu : Above c u) :
    ¬ DenLimit B N f S s d u 0 := by
  induction s using induction_on_min generalizing N f c with
  | empty =>
    intro hlim
    specialize hlim (l := pure ()) (t := 0) (by simp [Deep])
    simp only [mon, prod_empty, inv_one, one_smul, heights_empty] at hlim
    exact (h.valid.atY ..).den_ne_zero (h.pos u hu) (tendsto_nhds_unique tendsto_const_nhds hlim)
  | insert j s hj ih =>
    intro hlim
    have hj' : j ∉ s := fun he => (hj _ he).false
    have hs k (hk : k ∈ s) : S k ⊆ S j := hS (hj k hk).le
    obtain ⟨g,k,hg,hk,hinner⟩ :=
      (RayTheorem.bounds (h.mask (S j) (fun i _ => hu i))).limit
    have hd' i (hi : i ∈ s) : d i = deg (mask (S j) N) (S i) := by
      have he : ∑ a ∈ S i, mask (S j) N a = ∑ a ∈ S i, N a :=
        sum_congr rfl (fun a ha => ite_eq_left (hs _ hi ha))
      rw [hd i (mem_insert_of_mem hi), deg, deg, he]
    apply ih hd' hg le_rfl (fun i => hc.trans_lt (hu i))
    intro α l t ht
    let t' (x : α × ℝ) i := if i = j then x.2 else t x.1 i
    have ht' : Deep (insert j s) t' (l ×ˢ atTop) := by
      intro i hi
      obtain rfl|hi := mem_insert.mp hi
      · simp [t']; exact tendsto_snd
      simp only [t', ite_eq_right (hj _ hi).ne']
      exact (ht _ hi).comp tendsto_fst
    have hl := (hlim ht').const_mul k⁻¹
    rw [mul_zero] at hl
    apply tendsto_outer hl
    filter_upwards [ht.large 1] with a ha
    have hy := heights_above (S := S) hc (fun i hi => (ha i hi).le) hu
    have htend := ((hinner _ (fun i => hc.trans_lt (hy i))).const_mul k⁻¹).const_smul
      (mon s d (t a))⁻¹
    rw [inv_mul_cancel_left₀ hk] at htend
    refine htend.congr (fun b => ?_)
    have hei i (hi : i ∈ s) : t' (a,b) i = t a i := ite_eq_right (hj _ hi).ne'
    have hem : mon s d (t' (a,b)) = mon s d (t a) :=
      prod_congr rfl (fun i hi => by rw [hei i hi])
    have hey := mask_add_dil (S j) (heights S s (t a) u) b
    rw [mask_compl_heights hs] at hey
    rw [heights_insert hj', heights_congr hei, mon_insert hj', hem,
      show t' (a,b) j = b from ite_eq_left rfl, hd j (mem_insert_self ..), deg, zpow_natCast,
      Fr.atY_mask, h.toLogs.atY_atY, hey, sum_mask, Complex.real_smul, Complex.real_smul]
    push_cast
    ring

/-! ## Frames at the corner -/

abbrev Param (B : Pairing n) := ↥(Fr.steps B) → Mat n

def clip (B : Pairing n) (p : ℤ) : ↥(Fr.steps B) :=
  ⟨max (-B.L) (min p (B.L+1)), mem_Icc.mpr (by constructor <;> omega)⟩

lemma fil_clip {G : Filtration n} {g : Mat n} (hg : IsUnit g) (h : B.Positive (push g G)) (p : ℤ) :
    G p = G (clip B p) := by
  let F := push g G
  have hl q (hq : q ≤ -(B.L:ℤ)) : F q = ⊤ := eq_top_iff.mpr (h.top ▸ h.anti hq)
  have hu q (hq : (B.L:ℤ)+1 ≤ q) : F q = ⊥ := eq_bot_iff.mpr (h.bot ▸ h.anti hq)
  have he : F p = F (clip B p) := by
    change F p = F (max _ (min _ _))
    by_cases hp : p ≤ -(B.L:ℤ)
    · rw [hl p hp, hl _ (by omega)]
    by_cases hp' : (B.L:ℤ)+1 ≤ p
    · rw [hu p hp', hu _ (by omega)]
    congr 1; omega
  ext x
  rw [← mulVec_mem_push_iff hg, ← mulVec_mem_push_iff hg (x := x)]
  exact iff_of_eq (congrArg (_ ∈ ·) he)

def base (N : r → Mat n) (m : Param B) (x : r → ℝ) : Fr n :=
  (Fr.mk (fun p => m (clip B p)) 1).act (shift N (fun i => (x i : ℂ)))

def coord (x y : r → ℝ) : r → ℂ := imVec y + (fun i => (x i : ℂ))

omit [DecidableEq r] [Fintype r] in
@[simp] lemma coord_im (x y : r → ℝ) (i : r) : (coord x y i).im = y i := by simp [coord]

/-- Properties needed at fixed q (uniform cutoff c). -/
structure Local (B : Pairing n) (N : r → Mat n) (c : ℝ) (q : r → ℂ) (f : Fr n) : Prop where
  valid : f.Valid
  pos {y} : Above c y → Small q y → B.Positive (f.atY N y).fil
  lowers (i) : q i = 0 → Lowers (N i) f.fil

structure Model (B : Pairing n) (N : r → Mat n) where
  logs : B.Logs N
  c : ℝ
  one_le : 1 ≤ c
  m : (r → ℂ) → Param B
  analytic : AnalyticAt ℝ m 0
  good : ∀ᶠ q in 𝓝 0, ∀ x, Local B N c q (base N (m q) x)

def Model.frame (w : Model B N) (q : r → ℂ) (x y : r → ℝ) : Fr n :=
  (base N (w.m q) x).atY N y

omit [DecidableEq r] in
lemma model {G : (r → ℂ) → Filtration n} (h : B.Corner N G) :
    ∃ w : Model B N, ∀ᶠ q in 𝓝 0, ∀ x y,
      (w.frame q x y).fil = push (shift N (coord x y)) (G q) := by
  obtain ⟨R,ha,hR⟩ := h.framed
  obtain ⟨c,hp⟩ := h.pos
  let m q : Param B := fun p => R q p
  have hm : AnalyticAt ℝ m 0 := AnalyticAt.pi (fun p => (ha _).restrictScalars)
  let z := imVec (fun _ : r => c+1)
  have hz : High c z := fun i => by simp [z]
  have hproj : ∀ᶠ q in 𝓝 0, ProjectsFil (fun p => m q (clip B p)) (G q) := by
    have hs : ∀ᶠ q in 𝓝 0, Small q (fun i => (z i).im) :=
      eventually_all.mpr (fun i => (continuous_apply i).norm.continuousAt.tendsto.eventually
        (ge_mem_nhds (by simp only [Pi.zero_apply, norm_zero]; exact Real.exp_pos _)))
    filter_upwards [hs,hR] with q hq hproj p
    rw [fil_clip (shift_unit ..) (hp z hz q hq) p]
    exact hproj _
  have he : ∀ᶠ q in 𝓝 0, ∀ x y,
      ((base N (m q) x).atY N y).fil = push (shift N (coord x y)) (G q) := by
    filter_upwards [hproj] with q hq x y
    rw [base, Fr.fil_atY, Fr.fil_act, hq.fil, coord, h.toLogs.shift_add, push_mul]
  refine ⟨⟨h.toLogs, max c 1, le_max_right _ _, m, hm, ?_⟩, he⟩
  filter_upwards [hproj, he, h.lowers] with q hq he hl x
  refine ⟨hq.valid.act (shift_unit ..), ?_, ?_⟩
  · intro y hy hs
    rw [he]
    refine hp _ (fun i => ?_) _ (fun i => ?_)
    · rw [coord_im]
      exact (le_max_left _ _).trans_lt (hy i)
    · rw [coord_im]; exact hs i
  · intro i hi
    rw [base, Fr.fil_act, hq.fil]
    exact (hl i hi).push_of_commute (h.toLogs.comm_shift i _)

/-! ## Rays -/

omit [DecidableEq r] [Fintype r] in
lemma zero_small (y : r → ℝ) : Small 0 y := fun i => by simp; exact Real.exp_nonneg _

lemma Local.face {q} {f : Fr n} (h : Local B N c q f) (hl : B.Logs N)
    {y} (hy : Above c y) (hs : Small q y) {I : Finset r} (hz : ∀ i ∈ I, q i = 0) :
    Orbit B (mask I N) (f.atY N (mask Iᶜ y)) c where
  toLogs := hl.mask I
  valid := h.valid.atY ..
  pos v hv := by
    rw [Fr.atY_mask, hl.atY_atY]
    apply h.pos
    · intro i
      by_cases hi : i ∈ I
      · simpa [mask, hi] using hv i
      · simpa [mask, hi] using hy i
    · intro i
      by_cases hi : i ∈ I
      · rw [hz i hi, norm_zero]; exact Real.exp_nonneg _
      · simpa [mask, hi] using hs i
  lowers i := by
    by_cases hi : i ∈ I
    · rw [mask, ite_eq_left hi, Fr.fil_atY]
      exact (h.lowers i (hz i hi)).push_of_commute (hl.comm_shift i _)
    rw [mask, ite_eq_right hi]
    intro p v _
    rw [zero_mulVec]; exact zero_mem _

namespace Model
variable (w : Model B N)

section
omit [DecidableEq r]
lemma nonneg : 0 ≤ w.c := zero_le_one.trans w.one_le

lemma orbit (x : r → ℝ) : Orbit B N (base N (w.m 0) x) w.c := by
  have hf := w.good.self_of_nhds x
  exact ⟨w.logs, hf.valid, (fun y hy => hf.pos hy (zero_small y)), fun i => hf.lowers i rfl⟩

def Δ (q : r → ℂ) (x y : r → ℝ) := (w.frame q x y).den B

def err (q : r → ℂ) (x y : r → ℝ) :=
  (w.frame q x y).aNum B - w.Δ q x y • lin N y

def metric (v : n → ℂ) (q : r → ℂ) (x y : r → ℝ) :=
  (w.frame q x y).hNum B *ᵥ v

include w in
lemma poly :
    Fr.Poly (fun z : Param B × (r → ℝ) × (r → ℝ) => (base N z.1 z.2.1).atY N z.2.2) := by
  unfold base
  refine Fr.Poly.atY ?_ w.logs IsPoly.id.snd.snd
  apply Fr.Poly.act
  · exact ⟨(fun p => IsPoly.id.fst.apply (clip B p)), IsPoly.const⟩
  · exact w.logs.isPoly_shift.comp (IsPoly.pi_iff.mpr (fun i =>
      (IsPoly.clm Complex.ofRealCLM).comp (IsPoly.id.snd.fst.apply i)))

lemma Δ_good : Good w.Δ :=
  ⟨_, _, _, _, _, w.analytic, w.poly.den B, fun _ _ _ => rfl⟩

lemma err_good : Good w.err :=
  ⟨_, _, _, _, _, w.analytic,
    (w.poly.aNum B).sub ((w.poly.den B).smul ((isPoly_lin N).comp IsPoly.id.snd.snd)),
    fun _ _ _ => rfl⟩

lemma metric_good (v : n → ℂ) : Good (w.metric v) :=
  ⟨_, _, _, _, _, w.analytic, isPoly_matVec (w.poly.hNum B) IsPoly.const, fun _ _ _ => rfl⟩

end

variable [RayTheorem]

lemma Δ_ray (I : Finset r) : Ray w.Δ w.c I (deg N I) := by
  filter_upwards [w.good] with q h x y hy hs hz
  have hb := (RayTheorem.bounds ((h x).face w.logs hy hs hz)).den y
    (fun i => w.nonneg.trans_lt (hy i))
  simp only [Fr.atY_mask, w.logs.atY_atY, mask_add_dil, sum_mask] at hb
  simp only [deg, zpow_natCast]
  exact hb

lemma metric_ray {v : n → ℂ} {I : Finset r} {k : ℤ} (hv : v ∈ mw (∑ i ∈ I, N i) k) :
    Ray (w.metric v) w.c I (deg N I + k) := by
  filter_upwards [w.good] with q h x y hy hs hz
  have hb := (RayTheorem.bounds ((h x).face w.logs hy hs hz)).h y
    (fun i => w.nonneg.trans_lt (hy i)) k v
  simp only [Fr.atY_mask, w.logs.atY_atY, mask_add_dil, sum_mask] at hb
  exact hb hv

lemma err_ray (I : Finset r) : Ray w.err w.c I (deg N I) := by
  filter_upwards [w.good] with q h x y hy hs hz
  have b := RayTheorem.bounds ((h x).face w.logs hy hs hz)
  have hy' i := w.nonneg.trans_lt (hy i)
  have h1 := b.a y hy'
  have h2 := (b.den y hy').smul
    ((tendsto_const_nhds (x := lin N (mask Iᶜ y))).isBigO_one ℝ)
  simp only [Fr.atY_mask, w.logs.atY_atY, mask_add_dil, sum_mask, lin_mask, smul_eq_mul,
    mul_one] at h1 h2
  simp only [err, Δ, frame, deg, zpow_natCast]
  have he t : lin N (dil I t y) = lin N (mask I (t • y)) + lin N (mask Iᶜ y) := by
    rw [add_comm, ← lin_add, mask_add_dil]
  simp only [he, smul_add, ← sub_sub]
  exact h1.sub h2

variable {u₀ x₀ : r → ℝ}

lemma Δ_limit (hS : Antitone S) (hu : Above w.c u₀) :
    ∃ D, Limit w.Δ S s (deg N ∘ S) x₀ u₀ D ∧ D ≠ 0 := by
  obtain ⟨D,hD⟩ := w.Δ_good.limit (s := s) (x₀ := x₀) (d := deg N ∘ S)
    hS w.one_le hu (fun _ _ => w.Δ_ray _)
  refine ⟨D, hD, ?_⟩
  rintro rfl
  refine no_zero_den_limit (s := s) (d := deg N ∘ S) hS (fun _ _ => rfl)
    (w.orbit x₀) w.nonneg hu ?_
  intro α l t ht
  exact hD tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_small _)

end Model

/-! ## Limits for the metric and pencil -/

variable {α : Type} {l : Filter α}

lemma cancel_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : α → ℂ} {f g : α → E} {D : ℂ} {v : E}
    (hd : Tendsto d l (𝓝 D)) (hn : D ≠ 0) (hg : Tendsto g l (𝓝 v))
    (he : ∀ᶠ a in l, g a = d a • f a) :
    ∃ x, Tendsto f l (𝓝 x) := by
  refine ⟨_, ((hd.inv₀ hn).smul hg).congr' ?_⟩
  filter_upwards [he, hd.eventually_ne hn] with a ha hn'
  rw [ha, inv_smul_smul₀ hn']

omit [LinearOrder ι] in
lemma mon_add {t : ι → ℝ} (ht : ∀ j ∈ s, 0 < t j) (d k : ι → ℤ) :
    mon s (fun j => d j + k j) t = mon s d t * mon s k t := by
  unfold mon
  rw [← prod_mul_distrib]
  exact prod_congr rfl (fun j hj => zpow_add₀ (ht j hj).ne' ..)

omit [LinearOrder ι] [Fintype n] in
lemma mon_sum {t : ι → ℝ} (ht : ∀ j ∈ s, 0 < t j) (k : ι → n → ℤ) (p : Finset n) :
    mon s (fun j => ∑ i ∈ p, k j i) t = ∏ i ∈ p, mon s (fun j => k j i) t := by
  induction p using Finset.induction with
  | empty => simp [mon]
  | @insert i p hi ih =>
    simp only [sum_insert hi, prod_insert hi, ← ih]
    exact mon_add ht _ _

namespace Model

variable [RayTheorem] [Fintype ι]

lemma limits (w : Model B N)
    (hN : ∀ i, Groups.IsRationalPoint ℚ (N i))
    {q : α → r → ℂ} {x u y : α → r → ℝ} {x₀ u₀ : r → ℝ}
    (hq : Tendsto q l (𝓝 0)) (hx : Tendsto x l (𝓝 x₀))
    (hu : Tendsto u l (𝓝 u₀)) (hu₀ : Above w.c u₀)
    (hS : Antitone S)
    {t : α → ι → ℝ} (ht : Deep s t l)
    (he : ∀ᶠ a in l, heights S s (t a) (u a) = y a)
    {F : α → Filtration n}
    (hs : ∀ᶠ a in l, Small (q a) (y a))
    (hf : ∀ᶠ a in l, B.Positive (F a) ∧ (w.frame (q a) (x a) (y a)).fil = F a) :
    MetricLimit l (fun a => B.H (F a)) ∧
    ∃ A, Tendsto (fun a => B.A (F a) - lin N (y a)) l (𝓝 A) := by
  have hs' : ∀ᶠ a in l, Small (q a) (heights S s (t a) (u a)) :=
    (he.and hs).mono fun _ h => h.1.symm ▸ h.2
  have hv : ∀ᶠ a in l, (w.frame (q a) (x a) (y a)).Valid :=
    (hq.eventually w.good).mono fun _ h => (h _).valid.atY ..
  let d := deg N ∘ S
  obtain ⟨D,hD,hn⟩ := w.Δ_limit (s := s) (x₀ := x₀) hS hu₀
  have hd := hD hq hx hu ht hs'
  constructor
  swap
  · obtain ⟨v,hl⟩ := w.err_good.limit (s := s) (x₀ := x₀) (d := d)
      hS w.one_le hu₀ (fun _ _ => w.err_ray _)
    apply cancel_limit hd hn (hl hq hx hu ht hs')
    filter_upwards [hv, he, hf] with a hva hea hfa
    have hp := hfa.2.symm ▸ hfa.1
    rw [hea, err, hva.aNum_eq hp, Δ, hfa.2, ← smul_sub, smul_assoc]
  obtain ⟨M,k,hM,hQ,hk⟩ := (RayTheorem.bounds (w.orbit x₀)).joint hN S hS
  refine ⟨M,hM,hQ,fun a i => mon s (fun j => k j i) (t a), ?_, fun i => ?_⟩
  · filter_upwards [ht.large 0] with a ha
    refine ⟨fun _ => mon_pos ha, ?_⟩
    rw [← mon_sum ha]
    simp [mon, fun j => (hk j).2]
  obtain ⟨v,hl⟩ := (w.metric_good (M.col i)).limit
    (s := s) (x₀ := x₀) (d := fun j => d j + k j i)
    hS w.one_le hu₀ (fun j _ => w.metric_ray ((hk j).1 i))
  apply cancel_limit hd hn (hl hq hx hu ht hs')
  filter_upwards [hv, he, hf, ht.large 0] with a hva hea hfa ha
  have hp := hfa.2.symm ▸ hfa.1
  rw [hea, metric, hva.hNum_eq hp, smul_mulVec, hfa.2, mon_add ha d (fun j => k j i),
    mul_inv, mul_smul, smul_comm (mon s _ (t a))⁻¹ _ (_ *ᵥ _), smul_assoc]
  rfl

end Model

end Sector

open Sector

/-- Sector bound on classes via multi-variable asymptotics. -/
public theorem CornerBound.assemblyStep [RayTheorem] : CornerBound := by
  intro r n _ _ _ _ B N G F h hQ hN hf
  obtain ⟨w,hw⟩ := model h
  apply classBound_of_metrics hQ (hf.mono fun _ h => h.1)
  intro α U z hz hb
  let x a i := (z a i).re
  let y a i := (z a i).im
  have he a : coord (x a) (y a) = z a := by
    funext i
    apply Complex.ext <;> simp [coord, imVec, x, y]
  obtain ⟨x₀, -, hx⟩ := (isCompact_closedBall (0 : r → ℝ) 1).ultrafilter_le_nhds (U.map x)
    (le_principal_iff.mpr (show ∀ᶠ a in U, x a ∈ Metric.closedBall 0 1 from hb.mono
      (fun _ ha => mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ha))))
  change Tendsto x U (𝓝 x₀) at hx
  obtain ⟨k,S,hS,t,u,u₀,ht,hu,hu₀,hy⟩ := factor (y := y) w.nonneg (tendsto_deep_iff.mp hz)
  have hq : Tendsto (fun a => qexp (z a)) U (𝓝 0) := tendsto_qexp.comp hz
  have hf' : ∀ᶠ a in U, B.Positive (F (z a)) ∧
      (w.frame (qexp (z a)) (x a) (y a)).fil = F (z a) := by
    filter_upwards [hz.eventually hf, hq.eventually hw] with a ha hwa
    exact ⟨ha.1.positive, by rw [hwa, he, ← ha.2]⟩
  obtain ⟨hh,A,hA⟩ := w.limits hN hq hx hu hu₀ hS ht hy
    (Eventually.of_forall (fun _ i => (norm_qexp _ i).le)) hf'
  refine ⟨hh, lin N x₀ - Complex.I • A, ?_⟩
  have hx' : Tendsto (fun a => lin N (x a)) U (𝓝 (lin N x₀)) :=
    (isPoly_lin _).continuous.continuousAt.tendsto.comp hx
  refine (hx'.sub (hA.const_smul Complex.I)).congr (fun a => ?_)
  rw [← he a, coord, pencil_add, pencil_imVec, smul_sub, sub_sub_eq_add_sub, add_comm]
  rfl

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
