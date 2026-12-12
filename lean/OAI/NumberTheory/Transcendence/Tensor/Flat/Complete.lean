module

public import OAI.NumberTheory.Transcendence.Tensor.Flat.Compact
public import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice
import OAI.NumberTheory.Transcendence.Tensor.Tropical.Block

/-!
# Profiles characterize TP

For finite site sets containing all relevant sites, tropical separation
compares a tensor with the wire budget. A successful transaction implies
a TP bound. Otherwise we extract a high price making wires cheap. In an
ultralimit this gives an appropriate profile.

This direction complements `Tropical/Block` (already providing that TP
bounds imply successful transactions).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open WireGeometry Tropical Filter Topology
open scoped Classical

variable {S : Type} [Fintype S] [Nonempty S]

section Budget

variable {f : S → Plane} (hf : Function.Injective f) {p : ℝ} (hp : 0 < p)

omit [Nonempty S] in
/-- Any resource made available from a word of the wire-budget
basket admits an exact wire supply. -/
lemma avail {X : Type} {L : Layout S X} {T : X → ℂ} {k n : ℕ}
    (h : Avail ((budget hf hp).asStrict.traj.atN n) L k T) :
    Supply (L.map f) T (p * n) := by
  obtain ⟨r, ⟨w, hc, e⟩, hr⟩ := h
  let I := {x : S × S // x.1 ≠ x.2}
  let v (i : I) := Raw.edge i.val.1 i.val.2 (Fin 2)
  let d (i : I) := dist (f i.val.1) (f i.val.2)
  let s (i : I) := (v i).power (w i)
  have eq : r.obj = (Raw.pi s).obj := by
    rw [← e, Raw.pi_obj]
    simp only [s, Raw.power_obj]
    rfl
  have hv (i) : Supply ((v i).lay.map f) (v i).val (d i) := by
    change Supply ((Layout.wire _ _ (Fin 2)).map f) (wire _ _) _
    simpa [Layout.wire, bits_fin_two, d] using supply_wire (f i.val.1) (f i.val.2) (Fin 2)
  have hs (i) : Supply ((s i).lay.map f) (s i).val (w i * d i) := by
    change Supply ((Layout.pi _).map f) _ _
    rw [Layout.map_pi]
    exact (hv i).tpow _

  have hw : Supply ((Raw.pi s).lay.map f) (Raw.pi s).val (p * n) := by
    change Supply ((Layout.pi _).map f) _ _
    rw [Layout.map_pi]
    refine (supply_tpi hs).mono ?_
    change ∑ i, w i * (d i / p) ≤ ↑n at hc
    simp only [← mul_div_assoc, ← Finset.sum_div, div_le_iff₀ hp] at hc
    rwa [mul_comm p]
  obtain ⟨F, hF, _, he⟩ := (hr.source eq).map f
  exact hw.res ⟨F, hF, he⟩

omit [Nonempty S] in
lemma tp_budget (r : Raw S)
    (h : Tx (ray .strict r.obj) (budget hf hp).asStrict.traj) :
    TP (r.lay.map f) r.val p := by
  intro ε he
  obtain ⟨d, hd⟩ := exists_nat_gt (1/ε)
  have hd0 : 0 < (d:ℝ) := lt_trans (by positivity) hd
  obtain ⟨k, hk⟩ := h 0 d (by exact_mod_cast hd0)
  filter_upwards [hk] with n hn
  obtain ⟨I, _, G, hI, hG, hg⟩ := hn (r.power n) (by
    rw [ray_atN (Obj.allowed_strict _), Raw.power_obj]
    exact Set.mem_singleton _)
  refine ⟨I, inferInstance, G, ?_, fun i => ?_, funext (fun x => ?_)⟩
  · have hle : (↑(n / d):ℝ) ≤ ε*n := by
      rw [← mul_le_mul_iff_left₀ hd0]
      refine le_trans (b := (n:ℝ)) ?_ ?_
      · exact_mod_cast Nat.div_mul_le_self n d
      · linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hd).le (Nat.cast_nonneg n)]

    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle)
    rw [Real.rpow_natCast, ← Nat.card_eq_fintype_card]
    exact_mod_cast hI
  · have e := Layout.map_pi (fun _ : Fin n => r.lay) f
    rw [Layout.pow, ← e]
    exact (avail hf hp (hG i)).mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  · rw [Finset.sum_apply]
    exact hg x

include hf in
lemma separate [PriceGeometry] (r : Raw S) (h : ¬ TP (r.lay.map f) r.val p) :
    ∃ v : Traj S .strict → ℝ, IsPrice Tx v ∧ p ≤ v (ray .strict r.obj) ∧
      ∀ a b, distOf v a b ≤ dist (f a) (f b) := by
  rcases le_or_gt p 0 with hp|hp
  · exact ⟨_, isPrice_zero, hp, fun _ _ => dist_nonneg⟩
  let x := ray .strict r.obj
  let y := (budget hf hp).asStrict.traj
  obtain ⟨v, hv, g⟩ : ∃ v, IsPrice Tx v ∧ v y < v x := by
    by_contra! g
    exact h (tp_budget hf hp r
      ((stable_ray (Obj.allowed_strict _)).compare (Basket.stable _) g))
  have hx := (hv.nonneg tx_compatible _).trans_lt g
  have hs : 0 ≤ p / v x := by positivity
  refine ⟨_, hv.scale hs, (div_mul_cancel₀ _ hx.ne').symm.le, fun a b => ?_⟩

  refine (dist_le_budget hf hp (hv.scale hs) a b).trans
    (mul_le_of_le_one_left dist_nonneg ((div_le_one hp).mpr ?_))
  exact (mul_le_mul_of_nonneg_left g.le hs).trans_eq (div_mul_cancel₀ _ hx.ne')

end Budget

section Lift

variable (f : Plane → S) {v : Traj S .strict → ℝ}

def rho (v : Traj S .strict → ℝ) {X : Type} (L : Layout Plane X) (T : X → ℂ) : ℝ :=
  if _ : Finite X then
    if T = 0 then 0 else 2 ^ valOf v (L.map f) T
  else 0

omit [Fintype S] [Nonempty S] in
lemma rho_nn {X : Type} (L : Layout Plane X) (T : X → ℂ) : 0 ≤ rho f v L T := by
  unfold rho
  split
  · split <;> positivity
  · exact le_rfl

omit [Fintype S] [Nonempty S] in
lemma rho_zero {X : Type} (L : Layout Plane X) : rho f v L 0 = 0 := by simp [rho]

omit [Fintype S] [Nonempty S] in
lemma rho_ne {X : Type} [Finite X] (L : Layout Plane X) {T : X → ℂ} (h : T ≠ 0) :
    rho f v L T = 2 ^ valOf v (L.map f) T := by
  rw [rho, dite_eq_left (inferInstance : Finite X), ite_eq_right h]

def fromPrice (hv : IsPrice Tx v) : Profile where
  ρ := rho f v
  nonneg := rho_nn f
  zero := rho_zero f
  mono := by
    intro X Y _ _ _ _ L M T U h
    by_cases hu : U = 0
    · rw [hu, rho_zero]
      exact rho_nn ..
    have ht : T ≠ 0 := by
      rintro rfl
      obtain ⟨_, _, e⟩ := h
      exact hu (funext (fun y => by simp [e]))
    rw [rho_ne _ _ hu, rho_ne _ _ ht]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hv.val_res hu (h.map f))
  prod := by
    intro I _ X _ _ L T
    by_cases h : ∃ i, T i = 0
    · obtain ⟨i, hi⟩ := h
      have he : tpi T = 0 := funext (fun _ =>
        Finset.prod_eq_zero (Finset.mem_univ i) (congrFun hi _))
      rw [he, rho_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, rho_zero])).symm
    push Not at h
    let r (i) := Raw.of ((L i).map f) (T i) (h i)
    have hn : tpi T ≠ 0 := (Raw.pi r).ne_zero
    simp only [rho_ne _ _ hn, Layout.map_pi, rho_ne _ _ (h _),
      ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    change valOf v (Raw.pi r).lay (Raw.pi r).val = ∑ i, valOf v (r i).lay (r i).val
    rw [valOf_raw (Raw.pi r)]
    simp only [valOf_raw, Raw.pi_obj, ray_prod _ (fun _ => Obj.allowed_strict _), hv.prod]
  weak := by
    intro _
    refine ⟨_, hv.charge_nonneg, ?_⟩
    intro X _ _ L _ I _ _ T
    by_cases hs : ∑ i, T i = 0
    · refine ⟨Classical.arbitrary I, ?_⟩
      rw [hs, rho_zero]
      exact mul_nonneg (rho_nn ..) (by positivity)
    let J := Finset.univ.filter (fun i => T i ≠ 0)
    have mem (i) : i ∈ J ↔ T i ≠ 0 := by simp [J]
    have jne : J.Nonempty := by
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
      exact ⟨i, (mem i).mpr hi⟩
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image J (fun i => valOf v (L.map f) (T i)) jne
    refine ⟨i, ?_⟩
    rw [rho_ne _ _ hs, rho_ne _ _ ((mem i).mp hi), ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (hv.sum_val _ T hs (card_le_rpow_bits _) (fun j hj => hmax j ((mem j).mpr hj)))

end Lift

variable [PriceGeometry] [MetricResults]

lemma local_profile {X : Type} [Finite X] {L : Layout Plane X} {T : X → ℂ}
    {p : ℝ} (h : ¬ TP L T p) (s : Finset Plane) :
    ∃ v : Profile, 2 ^ p ≤ v.ρ L T ∧
      ∀ {Y : Type} [Finite Y] {M : Layout Plane Y} {U : Y → ℂ} {q : ℝ},
        M.supp ⊆ s → TP M U q → v.ρ M U ≤ 2 ^ q := by
  obtain ⟨J, _, _, f, g, hf, e⟩ := finite_sites _ (L.finite_supp.union s.finite_toSet)
  have he {Y : Type} (M : Layout Plane Y) (hM : M.supp ⊆ L.supp ∪ (s : Set Plane)) :
      (M.map g).map f = M := by
    rw [← Layout.map_comp]
    exact (M.map_congr (g := id) (fun x hx => e x (hM hx))).trans M.map_id
  have ht : T ≠ 0 := by rintro rfl; exact h (TP.zero _ _)
  let r := Raw.of (L.map g) T ht
  obtain ⟨w, hw, hp, hd⟩ := separate hf r (p := p)
    (show ¬ TP ((L.map g).map f) T p by rwa [he L Set.subset_union_left])
  refine ⟨fromPrice g hw, ?_, ?_⟩
  · change _ ≤ rho _ _ _ _
    rw [rho_ne _ _ ht]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    exact hp.trans_eq (valOf_raw r).symm
  intro Y _ M U q hM hU
  change rho _ _ _ _ ≤ _

  by_cases hu : U = 0
  · rw [hu, rho_zero]
    positivity
  rw [rho_ne _ _ hu]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [← one_mul q]
  refine hw.val_tp hf zero_le_one (by simpa) hu ?_
  rwa [he M (hM.trans Set.subset_union_right)]

public theorem assemblyStepComplete : TPComplete where
  of_profiles := by
    intro X _ _ L T p h
    refine TP.of_forall_lt fun q hq => ?_
    by_contra hn
    choose w h1 h2 using local_profile hn
    obtain ⟨v, hv, lim⟩ := Profile.compact (Ultrafilter.of atTop) w (by
      intro Y _ _ M U c hU
      apply Ultrafilter.of_le
      filter_upwards [eventually_ge_atTop M.finite_supp.toFinset] with s hs
      exact h2 s (fun x hx => hs (by simpa)) hU)
    exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hq).not_ge
      ((ge_of_tendsto (lim L T) (.of_forall h1)).trans (h v hv))

end OAI.NumberTheory.Transcendence.Tensor.Flat
