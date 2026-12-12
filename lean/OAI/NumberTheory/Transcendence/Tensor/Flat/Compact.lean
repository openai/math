module

public import OAI.NumberTheory.Transcendence.Tensor.Flat.Profile
public import OAI.NumberTheory.Transcendence.Tensor.Robust.BlockSpec
public import OAI.NumberTheory.Transcendence.Tensor.Price.Width

/-!
# Approximation of ordinary flats by probes

* Compactness (in ultralimit form) of profiles with capacity constraints.
* A directed family of products of wires to *probe* flatness. If
  total defect stays bounded, the limit prices wires exactly.
* Relative to two assembly nodes (TP characterization and block
  obstruction), existence of an ordinary flat: wires cannot be
  discounted in TP, so there are profiles paying close to full cost
  even for large probes.
* Eventual approximation of a fixed flat upper-bound test among general
  profiles on adding a probe.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter Topology
open scoped Classical

class TPComplete : Prop where
  of_profiles {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {T : X → ℂ} {p : ℝ} :
    (∀ v : Profile, v.Good → v.ρ L T ≤ 2 ^ p) → TP L T p

namespace Profile

variable {ι : Type}

lemma compact (u : Ultrafilter ι) (w : ι → Profile)
    (h : ∀ {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {T : X → ℂ} {p : ℝ},
      TP L T p → ∀ᶠ i in u, (w i).ρ L T ≤ 2 ^ p) :
    ∃ v : Profile, v.Good ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (T : X → ℂ),
        Tendsto (fun i => (w i).ρ L T) u (𝓝 (v.ρ L T)) := by
  let f {X : Type} (L : Layout Plane X) (T : X → ℂ) :=
    limUnder (u : Filter ι) (fun i => (w i).ρ L T)
  have lim {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (T) :
      Tendsto (fun i => (w i).ρ L T) u (𝓝 (f L T)) := by
    obtain ⟨p, hp⟩ := exists_tp_format L
    have ev : ∀ᶠ i in u, (w i).ρ L T ∈ Set.Icc 0 (2 ^ p) :=
      (h (hp T)).mono (fun i hi => ⟨(w i).nonneg .., hi⟩)
    obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds
      (u.map (fun i => (w i).ρ L T)) (le_principal_iff.mpr ev)
    exact tendsto_nhds_limUnder ⟨x, hx⟩

  let v : Profile :=
    { ρ := f
      nonneg := fun _ _ => ge_of_tendsto (lim _ _) (.of_forall fun i => (w i).nonneg ..)
      zero := fun _ => tendsto_nhds_unique (lim _ _)
        (tendsto_const_nhds.congr' (.of_forall fun i => ((w i).zero ..).symm))
      mono := fun e => le_of_tendsto_of_tendsto (lim _ _) (lim _ _)
        (.of_forall fun i => (w i).mono e)
      prod := fun L T => tendsto_nhds_unique (lim _ _)
        ((tendsto_finsetProd Finset.univ (fun j _ => lim (L j) (T j))).congr'
          (.of_forall fun i => ((w i).prod L T).symm))
      weak := by
        intro s
        obtain ⟨c, hc⟩ := exists_width s.finite_toSet
        refine ⟨c, hc.nonneg, ?_⟩
        intro X _ _ L hL I _ _ T
        obtain ⟨j, hj⟩ := (frequently_exists (p := fun j i =>
          (w i).ρ L (∑ j, T j) ≤ (w i).ρ L (T j) * 2 ^ ((w i).overhead s * bits I))
          (l := (u : Filter ι))).mp
          (Eventually.of_forall (fun i => (w i).sum hL T)).frequently

        refine ⟨j, le_of_tendsto_of_tendsto_of_frequently (lim _ _)
          ((lim _ _).mul tendsto_const_nhds) ?_⟩
        have hg : TP (sh s I) (shared _ _ ℂ) (c * bits I) :=
          hc.tp _ (fun a => a.property) _
        refine (hj.and_eventually (h hg)).mono (fun i hi => hi.1.trans
          (mul_le_mul_of_nonneg_left ?_ ((w i).nonneg ..)))
        exact ((w i).sh_eq_exp _ _).symm.trans_le hi.2 }
  refine ⟨v, fun a b => ?_, lim⟩
  have hg : v.ρ (Layout.wire a b Bool) (wire Bool ℂ) ≤ 2 ^ (dist a b * bits Bool) :=
    le_of_tendsto (lim _ _) (h (tp_wire a b Bool))
  rwa [v.wire_eq, Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2), bits_bool, mul_one, mul_one] at hg

def defect (v : Profile) (W : Wires Plane) : ℝ :=
  ∑ i, (dist (W.src i) (W.dst i) - v.overhead {W.src i, W.dst i}) * bits (W.alphabet i)

lemma Good.defect_nn {v : Profile} (hv : v.Good) (W : Wires Plane) : 0 ≤ v.defect W :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (sub_nonneg.mpr (hv _ _)) (bits_nonneg _))

lemma wires (v : Profile) (W : Wires Plane) :
    v.ρ W.layout (W.tensor ℂ) = 2 ^ (W.cost - v.defect W) := by
  rw [Wires.layout, Wires.tensor, Wires.cost, v.prod, defect, ← Finset.sum_sub_distrib,
    Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  simp [v.wire_eq, sub_mul]

abbrev Scan := Finset (Plane × Plane) × ℕ

def scanU : Ultrafilter Scan := Ultrafilter.of atTop

def probe (i : Scan) : Wires Plane where
  E := ↥i.1
  src e := e.val.1
  dst e := e.val.2
  alphabet _ := Fin i.2 → Bool

lemma Good.probe_le {v : Profile} (hv : v.Good) (i : Scan) (a b : Plane) (h : (a, b) ∈ i.1) :
    (dist a b - v.overhead {a, b}) * i.2 ≤ v.defect (probe i) := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun e : (probe i).E =>
    (dist ((probe i).src e) ((probe i).dst e) - v.overhead {(probe i).src e, (probe i).dst e}) *
    bits ((probe i).alphabet e))
    (fun _ _ => mul_nonneg (sub_nonneg.mpr (hv _ _)) (bits_nonneg _))
    (Finset.mem_univ ⟨(a, b), h⟩))
  simp [probe, bits_fun]

lemma probe_limit (w : Scan → Profile) (C : ℝ)
    (h : ∀ᶠ i in scanU, (w i).Good ∧ (w i).defect (probe i) ≤ C) :
    ∃ v : Profile, v.Tight ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (T : X → ℂ),
        Tendsto (fun i => (w i).ρ L T) scanU (𝓝 (v.ρ L T)) := by
  obtain ⟨v, hv, lim⟩ := compact scanU w (fun ht => h.mono (fun _ hi => hi.1.tp ht))
  refine ⟨v, fun a b => le_antisymm (hv _ _) (le_of_forall_pos_le_add fun ε he => ?_), lim⟩

  obtain ⟨n, hn⟩ := exists_nat_gt (C/ε)
  have big : ∀ᶠ i in (scanU : Filter Scan), ({(a, b)}, n) ≤ i :=
    (Ultrafilter.of_le _) (eventually_ge_atTop _)
  have limD : Tendsto (fun i => (w i).overhead {a, b}) scanU (𝓝 (v.overhead {a, b})) := by
    have hp : 0 < v.ρ (sh {a, b} Bool) (shared _ _ ℂ) :=
      zero_lt_one.trans_le (v.one_le _ (shared_ne _ _))
    unfold overhead shPrice log Real.logb
    exact ((lim _ _).log hp.ne').div_const _
  refine ge_of_tendsto (limD.add_const ε) ?_
  filter_upwards [h, big] with i hi hi'
  have hp := (hi.1.probe_le i a b (hi'.1 (Finset.mem_singleton_self _))).trans hi.2
  have hlt : C < i.2 * ε := (div_lt_iff₀ he).mp (hn.trans_le (Nat.cast_le.mpr hi'.2))
  by_contra! he'
  linarith only [hp, hlt, mul_le_mul_of_nonneg_left he'.le (Nat.cast_nonneg i.2)]

lemma probe_ftp {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {T : X → ℂ}
    {p ε : ℝ} (h : FTP L T p) (he : 0 < ε) :
    ∀ᶠ i in scanU, ∀ v : Profile, v.Good → v.ρ L T ≤ 2 ^ (p + ε + v.defect (probe i)) := by
  by_contra! hx

  obtain ⟨q, hq⟩ := exists_tp_format L
  have : Nonempty Profile := by obtain ⟨_, v, _⟩ := hx.exists; exact ⟨v⟩
  let P (i) (v : Profile) := v.Good ∧ 2 ^ (p + ε + v.defect (probe i)) < v.ρ L T
  let w (i) := Classical.epsilon (P i)
  have hw : ∀ᶠ i in scanU, P i (w i) := hx.mono (fun i => Classical.epsilon_spec (p := P i))
  obtain ⟨v, hv, lim⟩ := probe_limit w (q - (p+ε)) (hw.mono fun i hi => ⟨hi.1, by
    have g := hi.2.le.trans (hi.1.tp (hq T))
    rw [Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)] at g
    linarith only [g]⟩)
  have low : 2 ^ (p + ε) ≤ v.ρ L T := ge_of_tendsto (lim L T)
    (hw.mono (fun _ hi => le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_add_of_nonneg_right (hi.1.defect_nn _))) hi.2.le))
  exact (low.trans (ftp_iff.mp h v hv)).not_gt (Real.rpow_lt_rpow_of_exponent_lt
    (by norm_num) (lt_add_of_pos_right _ he))

lemma defect_small [TPComplete] [BlockObstruction] (W : Wires Plane) :
    ∃ v : Profile, v.Good ∧ v.defect W ≤ 1 := by
  by_contra! h
  have ht : TP W.layout (W.tensor ℂ) (W.cost - 1) := by
    refine TPComplete.of_profiles (fun v hv => ?_)
    rw [v.wires]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h v hv])
  refine BlockObstruction.forbid W 1 one_pos (fun p η hη => ⟨?_⟩)
  exact
    { H := Unit
      I := Unit
      card_le := by
        simpa using Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hη.le
      z := fun _ => tpi (fun _ => W.tensor ℂ)
      price := fun _ => W.cost - 1
      tp := fun _ => by simpa using TP.tpi (fun _ : Unit => ht)
      expansion := fun k =>
        ⟨{default}, fun _ _ => by simp [mul_comm]; linarith, fun x =>
          ⟨0, by simp⟩⟩ }

theorem exists_tight [TPComplete] [BlockObstruction] : ∃ v : Profile, v.Tight := by
  choose w hw using fun i => defect_small (probe i)
  obtain ⟨v, hv, _⟩ := probe_limit w 1 (.of_forall hw)
  exact ⟨v, hv⟩

lemma overhead_bounded (s : Finset Plane) :
    ∃ c, 0 ≤ c ∧ ∀ v : Profile, v.Good → v.overhead s ≤ c := by
  obtain ⟨c, hc⟩ := exists_width s.finite_toSet
  refine ⟨c, hc.nonneg, fun v hv => ?_⟩
  have hg : TP (sh s Bool) (shared _ _ ℂ) (c * bits Bool) := hc.tp _ (fun a => a.property) _
  have hp := hv.tp hg
  rwa [v.sh_eq_exp, bits_bool, mul_one, mul_one,
    Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)] at hp

variable {X : Type} [Finite X] [Nonempty X]

def SpanLaw (L : Layout Plane X) (ε : ℝ) (n : ℕ) : Prop :=
  ∀ v : Profile, v.Good → ∀ (p : ℝ) (A : Set ((Fin n → X) → ℂ)),
    (∀ T ∈ A, IsSymmetric T) →
    (∀ T ∈ A, v.ρ (L.pow n) T ≤ 2 ^ (p * n)) →
    ∀ T ∈ Submodule.span ℂ A, v.ρ (L.pow n) T ≤ 2 ^ ((p+ε) * n)

theorem eventually_span (L : Layout Plane X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, SpanLaw L ε n := by
  let s := L.finite_supp.toFinset
  have sub : L.supp ⊆ s := by simp [s]
  obtain ⟨c, hc0, hc⟩ := overhead_bounded s
  filter_upwards [eventually_compress (I := X) (K := ℂ)
    (by positivity : 0 < ε/(c + 1))] with n hn
  intro v hv p A hs hp T hT
  obtain ⟨k, U, a, hk, hU, rfl⟩ := hn A hs T hT

  refine (v.bound_sum ((L.supp_pow n).trans sub)
    (fun i => (v.smul_le _ _ (a i)).trans (hp _ (hU i)))).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [add_mul]
  refine add_le_add_right ((mul_le_mul ((hc _ hv).trans (le_add_of_nonneg_right zero_le_one))
    hk (bits_nonneg _) (by positivity)).trans_eq ?_) _
  field_simp

/-- Same probe works all tensors in fixed format at a fixed FTP bound. -/
theorem probe_uniform (L : Layout Plane X) (p : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in scanU, ∀ v : Profile, v.Good →
      ∀ T, FTP L T p → v.ρ L T ≤ 2 ^ (p + ε + v.defect (probe i)) := by
  obtain ⟨n, hn, hlaw⟩ := ((eventually_gt_atTop 0).and (eventually_span L (half_pos he))).exists
  let A := (fun T => tpow T n) '' {T | FTP L T p}
  obtain ⟨U, hU, hs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ A
  have ev : ∀ᶠ i in scanU, ∀ j, ∀ v : Profile, v.Good →
      v.ρ (L.pow n) (U j) ≤ 2 ^ ((p + ε/2 + v.defect (probe i)) * n) := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨T, hT, e⟩ := hU j
    refine (probe_ftp hT (half_pos he)).mono fun i hi v hv => ?_
    rw [← e, v.pow, Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    exact pow_le_pow_left₀ (v.nonneg ..) (hi _ hv) _

  refine ev.mono fun i hi v hv T hT => ?_
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [← v.pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
    show p + ε + v.defect (probe i) = p + ε/2 + v.defect (probe i) + ε/2 by ring]
  refine hlaw v hv _ (Set.range U) ?_ ?_ _ ?_
  · rintro _ ⟨j, rfl⟩
    obtain ⟨_, _, e⟩ := hU j
    rw [← e]
    exact isSymmetric_tpow _ _
  · rintro _ ⟨j, rfl⟩
    exact hi j _ hv
  · rw [hs]
    exact Submodule.subset_span ⟨T, hT, rfl⟩

end Profile
end OAI.NumberTheory.Transcendence.Tensor.Flat
