module

public import OAI.NumberTheory.RankCircuits.Bose.FlatMix

/-! # Extrusion by a hinge -/

@[expose] public section
noncomputable section

open scoped Classical
open OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology

namespace OAI.NumberTheory.RankCircuits.Bose

open Chip

variable {ι : Type*} {E S K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Field K]

/-- Translate a pair by t times a displacement. -/
def sweep (u : Pair E) (t : ℝ) (p : Pair E) : Pair E :=
  ⟨p.site + t • u.site, p.score + t*u.score⟩

@[simp] lemma sweep_zero (u p : Pair E) : sweep u 0 p = p := by simp [sweep]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Good.union {r : Pair E} {F G} (h : Good r F) (g : Good r G) : Good r (F∪G) :=
  fun p hp => (Finset.mem_union.mp hp).elim (h p) (g p)

lemma Good.sweep {r : Pair E} {F} (h : Good r F) {u : Pair E} (hu : u.score < 0)
    {s t} (ht : s ≤ t) :
    Good (sweep u s r) (F.image (sweep u t)) := by
  rintro _ hp
  obtain ⟨p,hm,rfl⟩ := Finset.mem_image.mp hp
  rcases h p hm with hp | rfl
  · exact .inl (add_lt_add_of_lt_of_le hp (mul_le_mul_of_nonpos_right ht hu.le))
  rcases ht.eq_or_lt with rfl | hlt
  · exact .inr rfl
  · exact .inl (by dsimp [Bose.sweep]; nlinarith)

namespace Heat

variable (L : Heat ι E K S) {r : Pair E} {F H : Finset (Pair E)}

/-- Hinge fee relative to row. -/
def tariff (r p : Pair E) : ℝ :=
  hingeCost (dist p.site r.site) ((r.score - p.score)/L.T)

/-- Fee for extruding. -/
def rate (u : Pair E) : ℝ :=
  hingeCost ‖u.site‖ (-u.score/L.T)

lemma tariff_shift (u : Pair E) (t : ℝ) (p q : Pair E) :
    L.tariff (sweep u t p) (sweep u t q) = L.tariff p q := by simp [tariff,sweep]

lemma tariff_sweep (u : Pair E) {s t : ℝ} (h : s ≤ t) (r : Pair E) :
    L.tariff (sweep u s r) (sweep u t r) = (t-s) * L.rate u := by
  rcases h.eq_or_lt with rfl | h
  · simp [tariff,hingeCost]
  have hp : t-s ≠ 0 := sub_ne_zero.mpr h.ne'
  dsimp [tariff,sweep]
  rw [dist_add_left,dist_eq_norm, ← sub_smul,norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr h.le)]

  unfold hingeCost rate
  rw [show -((r.score + s * u.score - (r.score + t * u.score))/L.T) =
      (t-s) * -(-u.score/L.T) by ring, mul_div_mul_left _ _ hp,mul_assoc]
  rfl

omit [NormedSpace ℝ E] in
lemma U_one_attach (p : Pair E) (h : Good r H) (hp : p.score < r.score ∨ p=r) :
    L.U r (insert p H) ≤ L.U r H + L.tariff r p := by
  have h' : Good r (H ∪ ({p} : Finset (Pair E)).image id) :=
    h.union (by simpa [Good])
  have := L.U_attach {p} r H id (fun _ => r) h' (by simp) (by simpa)
  simpa [tariff] using this

lemma U_sweep_le (hr : r ∈ F) (hf : Good r F)
    {u : Pair E} (hu : u.score < 0)
    {s t : ℝ} (hst : s ≤ t) (hh : Good (sweep u s r) H) :
    L.U (sweep u s r) (H ∪ F.image (sweep u t)) ≤
      L.U (sweep u s r) H + (t-s)*L.rate u + ∑ p ∈ F, L.tariff r p := by
  have h := hf.sweep hu hst
  have hr' := Finset.mem_image_of_mem (sweep u t) hr
  have e : insert (sweep u t r) H ∪ F.image (sweep u t) = H ∪ F.image (sweep u t) := by
    rw [Finset.insert_union,Finset.insert_eq_of_mem (Finset.mem_union_right _ hr')]
  rw [← e,← L.tariff_sweep u hst r]

  refine (L.U_attach F _ _ (sweep u t) (fun _ => sweep u t r)
    (e.symm ▸ hh.union h) (by simp) (fun p hp => hf.sweep hu (le_refl t) _
      (Finset.mem_image_of_mem _ hp))).trans
      (add_le_add (L.U_one_attach _ hh (h _ hr'))
        (Finset.sum_le_sum (fun p _ => (L.tariff_shift u t r p).le)))

lemma U_sweep_ge (hr : r ∈ F) (hf : Good r F)
    {u : Pair E} (hu : u.score < 0)
    {s t : ℝ} (hst : s ≤ t) :
    (t-s)*L.rate u ≤ L.U (sweep u s r) (F.image (sweep u t)) := by
  have h := hf.sweep hu hst
  have hr' := Finset.mem_image_of_mem (sweep u t) hr
  rw [← L.tariff_sweep u hst r, tariff, ← L.U_wire (h _ hr')]
  exact L.U_mono h (Finset.singleton_subset_iff.mpr hr')

variable [Price.Geometry]

lemma U_sweep_mix (hf : Good r F) {u : Pair E} (hu : u.score < 0)
    {s a b c t : ℝ} (ha : s ≤ a) (hb : s ≤ b) (ht : t ∈ Set.Icc 0 1)
    (hc : (1-t)*a+t*b=c) (hh : Good (sweep u s r) H) :
    L.U (sweep u s r) (H ∪ F.image (sweep u c)) ≤
      (1-t)*L.U (sweep u s r) (H ∪ F.image (sweep u a)) +
      t*L.U (sweep u s r) (H ∪ F.image (sweep u b)) := by
  have hc' : s ≤ c := by
    rw [← hc]
    linarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
      mul_nonneg ht.1 (sub_nonneg.mpr hb)]
  refine L.U_mix _ _ _ (hh.union (hf.sweep hu ha)) (hh.union (hf.sweep hu hb))
    (hh.union (hf.sweep hu hc')) ht ?_
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact ⟨x,by simp [hx],x,by simp [hx],by module,by linarith⟩
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  rw [← hc]
  refine ⟨sweep u a p, ?_, sweep u b p, ?_, ?_, ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
  · dsimp [sweep]; module
  · dsimp [sweep]; linarith

lemma extrusion (hr : r ∈ F) (hf : Good r F)
    {u : Pair E} (hu : u.score < 0) :
    L.U r (F ∪ F.image (sweep u 1)) = L.U r F + L.rate u := by
  have ez : F.image (sweep u 0) = F := by ext; simp
  let c := ∑ p ∈ F, L.tariff r p
  have tc : Tendsto (fun t : ℝ => t*c) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s:=Set.Ioi 0) (a:=(0:ℝ)) tendsto_id).mul_const c
  have ts : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc 0 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  apply le_antisymm
  · conv_rhs => rw [← add_zero (_+_)]
    refine ge_of_tendsto (tc.const_add _) ?_
    filter_upwards [ts] with t ht
    have hh : Good (sweep u 0 r) F := by simpa
    have hi : 0 ≤ 1 / t := div_nonneg zero_le_one ht.1.le
    have hm := (L.U_sweep_mix hf hu (le_refl 0) hi ⟨ht.1.le,ht.2⟩
      (c:=1) (by field_simp [ht.1.ne']; ring) hh).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (L.U_sweep_le hr hf hu hi hh) ht.1.le))
    rw [sweep_zero, ez, Finset.union_idempotent] at hm
    refine hm.trans_eq ?_
    dsimp [c]
    field_simp [ht.1.ne']
    ring

  · conv_rhs => rw [← add_zero (L.U _ _)]
    refine ge_of_tendsto (tc.const_add _) ?_
    filter_upwards [ts] with t ht
    let s := 1-1/t
    have hs : s ≤ 0 :=
      sub_nonpos.mpr ((le_div_iff₀ ht.1).mpr (by simpa using ht.2))
    have hs1 : s ≤ 1 := hs.trans zero_le_one
    have hi : (1-t)*1+t*s=0 := by unfold s; field_simp [ht.1.ne']; ring
    have hi' : t*((1-s)*L.rate u) = L.rate u := by linear_combination -L.rate u * hi
    have hh : Good (sweep u s r) ∅ := by simp [Good]
    have hm := (L.U_sweep_mix hf hu hs1 (le_refl s) ⟨ht.1.le,ht.2⟩ hi hh).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (L.U_sweep_le hr hf hu (le_refl s) hh) ht.1.le))
    rw [ez,Finset.empty_union,Finset.empty_union,U_empty,sub_self,zero_mul,
      add_zero,zero_add] at hm
    have hg := mul_le_mul_of_nonneg_left (L.U_sweep_ge hr hf hu hs1) ht.1.le
    rw [hi'] at hg
    have hv := (ez ▸ hf.sweep hu hs : Good (sweep u s r) F).union (hf.sweep hu hs1)
    have hm2 := L.U_mono hv Finset.subset_union_right
    have hm3 := L.U_increment _ r F _ F (by simp [hr]) hv
      (hf.union (by simpa using hf.sweep hu zero_le_one))
    linear_combination hm + hg + hm2 + hm3

end Heat
