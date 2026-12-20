module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Royal
public import OAI.NumberTheory.RankCircuits.LT.Whit.Bloom
public import OAI.NumberTheory.RankCircuits.LT.Finite.Rail

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

namespace Verse
open Amp

variable {S : Set Primes} {ω : (Ade ℚ)ˣ →* ℂ}
variable {t : Primes → ℂ} {f : GL2 (Ade ℚ) → ℂ}

variable {W : Amp (GL2 (Ade ℚ))}

abbrev leaves := Ade.placeU ℚ

lemma regal_std {z} :
    Regal z ↔ ∀ v, leaves.get v z ∈ leaves.std v := by
  constructor
  · rintro h ⟨_|p, v⟩
    · rw [Subsingleton.elim v zen]
      change zen.place.readU z ∈ zen.ballU
      simpa using h.1
    · change v.place.readU z ∈ v.ballU
      simpa [Spot.ballU_some] using h.2 p v
  intro h
  refine ⟨?_, ?_⟩
  · have h : zen.place.readU z ∈ zen.ballU := h zen.place
    simpa using h
  intro p v
  have h : v.place.readU z ∈ v.ballU := h v.place
  simpa [Spot.ballU_some] using h

abbrev thicket (S : Set Primes) : Subgroup (Ade ℚ)ˣ := leaves.patch (badPlaces ℚ S)

private lemma unit_all (hf : Singer S ω (fun p _ => t p) f)
    (h : ∀ z ∈ thicket S, ∀ x, f (x * diagA z) = f x)
    (z) (hz : Regal z) : ∀ x, f (x * diagA z) = f x := by
  refine leaves.bloom (badPlaces ℚ S) z (fun y => ∀ x, f (x * diagA y) = f x) (h _ ?_) ?_ ?_
  · refine ⟨leaves.clip_mem _ _, fun v => ?_⟩
    rw [leaves.get_clip]; split
    · exact regal_std.mp hz _
    exact one_mem _
  · rintro ⟨_|p, v⟩ good y _ hy x
    · rw [Subsingleton.elim v zen]
      change f (x * diagA (zen.place.postU (zen.place.readU z) * y)) = f x
      rw [hz.1, map_one, one_mul, hy]
    · have hp : p ∈ S := Classical.byContradiction (fun n => good ⟨p, n, rfl⟩)
      change f (x * diagA (v.place.postU (v.place.readU z) * y)) = f x
      rw [map_mul, ← mul_assoc, hy, ← Place.postG_diagA]
      exact (v.eK_act_fixed hf.continuous).mp (hf.sph p hp v) _ _
        (Spot.diagA_mem_ballG.mpr (hz.2 p v))
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (hf.continuous.comp (by fun_prop)) continuous_const

private lemma trapped (hf : Singer S ω (fun p _ => t p) f)
    (pad : Pad S W) (wf : W.act f = f) (p) (hp : p ∉ S) (v : Spot ℚ (some p))
    (z g) (ne : voice f (diagA z * crown g) ≠ 0) :
    ‖(v.place.readU z).val‖ = 1 := by
  let B := badPlaces ℚ S
  have nz : W ≠ 0 := by
    rintro rfl
    rw [zero_act] at wf
    exact ne (by rw [← wf, voice_zero]; rfl)
  rw [← leaves.clip_mul_compl B z, map_mul, mul_assoc] at ne
  have hx := (crown_root g).mono (Singer.sky_bad ℚ S).subset_compl_right
  have pk := hf.vv_pin pad wf ((bloom_roots _ (leaves.clip_mem _ _)).mul hx)
    (bloom_roots _ (leaves.clip_mem _ _)) ne
  have vb : v.place ∈ B := ⟨p, hp, rfl⟩
  rw [show v.place.readU z = leaves.get v.place (leaves.clip B z)
      from (leaves.get_clip_of_mem vb z).symm]
  exact diagA_stab_unit nz pk v.place

private lemma bud_low (hf : Singer S ω (fun p _ => t p) f)
    (pad : Pad S W) (wf : W.act f = f) (p) (hp : p ∉ S) (v : Spot ℚ (some p)) :
    ∀ᶠ z in 𝓝 0, ∀ x, ∀ y ∈ thicket S,
      f (x * v.place.postG (lower z) * diagA y) = f (x * diagA y) := by
  let k (s : (Ade ℚ)ˣ × v.F) := (diagA s.1)⁻¹ * v.place.postG (lower s.2) * diagA s.1
  have root (s) : Rooted (badPlaces ℚ S) (k s) :=
    whit_conj_root (fun w hw => Place.readG_postG_of_ne (fun e => hw (e ▸ ⟨p, hp, rfl⟩)) _) _
  have unif : ∀ᶠ s in 𝓝ˢ (thicket S : Set _) ×ˢ 𝓝 0, point (k s)*W=W := by
    refine (leaves.compact_patch _).mem_nhdsSet_prod_of_forall (fun y _ => ?_)
    rw [← nhds_prod_eq]
    have ct : Continuous k := by unfold k; fun_prop
    have t := ct.tendsto (y, 0)
    simp only [k, lower_zero, map_one, mul_one, inv_mul_cancel] at t
    exact (t.eventually pad.level).mono fun s e => e (root s)
  obtain ⟨_, hv, _, hu, h⟩ := mem_prod_iff.mp unif
  filter_upwards [hu] with z hz x y hy
  have s := hf.after_pad wf (h (a := (y, z)) ⟨subset_of_mem_nhdsSet hv hy, hz⟩)
  have := congrFun s (x * diagA y)
  rw [point_act _ hf.continuous] at this
  simpa only [k, mul_assoc, mul_inv_cancel_left] using this

lemma crown_exists (occ : Occurs S ω (fun p _ => t p)) {P} (pads : Pads (K := ℚ) S P) :
    ∃ f, Royal S ω t f := by
  have good : ∀ p ∈ S, Good ℚ p := fun p _ => clean p
  obtain ⟨i, f, hf, nf, wf⟩ : ∃ i, Attuned S ω (fun p _ => t p) (P i) := by
    obtain ⟨_, h, n⟩ := occ; exact (h.tune_up good n pads).exists
  have pd := pads.pad i
  let X := thicket S
  have : CompactSpace X := isCompact_iff_compactSpace.mp (leaves.compact_patch _)
  obtain ⟨A, h⟩ := exists_halo (X := X) (P := fun _ => True) Set.univ isCompact_univ
    (fun x => ⟨x, trivial, fun _ _ _ => rfl⟩)
  let m (x : X) := diagA x.val
  have cm : Continuous m := by unfold m; fun_prop
  have mr (x : X) : Rooted (badPlaces ℚ S) (m x) := bloom_roots _ x.property.1
  let F := (A.push m).act f
  have sn : Singer S ω (fun p _ => t p) F := hf.act
    ((A.within_univ.push m).mono (by rintro _ ⟨x, _, rfl⟩; exact mr x))
  have cf := hf.continuous
  have cv := continuous_voice cf
  have ap (x) : F x = A (fun y => f (x*m y)) :=
    push_apply _ cm (cf.comp (continuous_const.mul continuous_id))
  have d := Singer.sky_bad ℚ S
  have vp (x) : voice F x = A (fun y => voice f (x*m y)) := by
    unfold F; rw [voice_act _ cf]
    exact push_apply _ cm (cv.comp (continuous_const.mul continuous_id))
  refine ⟨F, sn, ?_, unit_all sn ?_, ?_, ?_⟩
  · obtain ⟨x, hx, n⟩ := hf.sounded good nf pd wf
    obtain ⟨g, hg⟩ := crown_full hx
    refine ⟨g, ?_⟩
    rw [hg, vp]
    let c := (voice f x)⁻¹
    have nonneg (y : X) : 0 ≤ (c * voice f (x*m y)).re := by
      rw [(hx.commute (mr y) d).eq]
      obtain e|e := eq_or_ne (voice f (m y*x)) 0
      · simp [e]
      rw [hf.vv_slide pd wf (hx.mono d.subset_compl_right) (mr y) e]
      simp [c, n]
    have pos := h.pos (f := fun y => c * voice f (x*m y))
      (continuous_const.mul (cv.comp (by fun_prop))) trivial nonneg ⟨1, by simp [c, m, n]⟩
    intro e
    rw [eval_left _ _ (by exact cv.comp (by fun_prop)), e, mul_zero] at pos
    exact (lt_irrefl (0:ℝ)) pos
  · intro z hz x
    rw [ap, ap]
    convert h.shift (f := fun y => f (x*m y)) (by fun_prop) trivial ⟨z, hz⟩ using 2
    funext y; simp [m, mul_assoc]
  · intro p hp v
    filter_upwards [bud_low hf pd wf p hp v] with z hz x
    rw [ap, ap]; congr 1; funext y; exact hz x _ y.property
  · intro p hp v z g ne
    by_contra e
    apply ne
    rw [vp, ← A.eval_zero]
    congr 1; funext y
    rw [mul_assoc, ((crown_root g).commute (mr y) d).eq, ← mul_assoc]
    unfold m
    rw [← map_mul]
    by_contra ny
    have := trapped hf pd wf p hp v _ _ ny
    rw [map_mul, Units.val_mul, norm_mul, (regal_std.mpr y.property.2).2 p v, mul_one] at this
    exact e this
