module

public import OAI.NumberTheory.Langlands.Prime

/-! Conjugacy properties of stabilizer slices. -/

public noncomputable section

open Set

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : Place F} {t : ℝ} {z : ZF K ι}

namespace PlacePt

theorem conj_mem_DF {x : PlacePt K} (hz : z ∈ x.DF ι) (y : ZF K ι) :
    y * z * y⁻¹ ∈ (ZF.subtype K ι y • x).DF ι := by
  rw [mem_DF, mem_D] at *
  rw [map_mul, map_mul, map_inv, mul_smul, inv_smul_smul, mul_smul, hz]

end PlacePt

theorem conj_mem_placeSlice (hz : z ∈ placeSlice K ι v t) (y : ZF K ι) :
    y * z * y⁻¹ ∈ placeSlice K ι v t := by
  obtain ⟨rfl, x, rfl, hz⟩ := hz
  exact ⟨by simp, _, x.place_smul ι y, PlacePt.conj_mem_DF hz y⟩

theorem conj_mem_frobs {v : FinPlace F} (hz : z ∈ frobs K ι v) (y : ZF K ι) :
    y * z * y⁻¹ ∈ frobs K ι v := conj_mem_placeSlice hz y

omit [Stabilizers K] in
private lemma conj_time (y : ZF K ι) :
    (1, y.2) * z * (1, y.2)⁻¹ = y * z * y⁻¹ :=
  Prod.ext (by simp [mul_comm]) rfl

theorem exists_conj_mem_DF (hz : z ∈ placeSlice K ι v t)
    {x : PlacePt K} (hx : x.place ι = v) :
    ∃ k : KF K ι, (1, k) * z * (1, k)⁻¹ ∈ x.DF ι := by
  obtain ⟨-, p, hp, hz⟩ := hz
  obtain ⟨y, rfl⟩ := (PlacePt.place_eq_place ..).mp (hp.trans hx.symm)
  exact ⟨y.2, by rw [conj_time]; exact PlacePt.conj_mem_DF hz y⟩

theorem placeSlice_eq_image (x : PlacePt K) (hx : x.place ι = v) (t : ℝ) :
    placeSlice K ι v t =
    (fun p : KF K ι × ZF K ι => (1, p.1)⁻¹ * p.2 * (1, p.1)) ''
      (univ ×ˢ ((x.DF ι : Set (ZF K ι)) ∩ ({Multiplicative.ofAdd t} ×ˢ univ))) := by
  subst v
  ext z
  constructor
  · intro hz
    obtain ⟨k, hk⟩ := exists_conj_mem_DF hz rfl
    have : ((1, k) * z * (1, k)⁻¹).1 ∈ ({Multiplicative.ofAdd t} : Set _) := by
      rw [← hz.1]; simp
    exact ⟨(k, _), ⟨trivial, hk, this, trivial⟩, by dsimp only; group⟩
  · rintro ⟨⟨k, y⟩, ⟨-, hy, ht, -⟩, rfl⟩
    have : y ∈ placeSlice K ι (x.place ι) t := ⟨ht, x, rfl, hy⟩
    simpa only [inv_inv] using conj_mem_placeSlice this (1, k)⁻¹

theorem isCompact_placeSlice : IsCompact (placeSlice K ι v t) := by
  obtain ⟨x, hx⟩ := PlacePt.place_surjective K ι v
  rw [placeSlice_eq_image x hx]
  exact (isCompact_univ.prod ((isCompact_singleton.prod isCompact_univ).inter_left
    (x.DF ι).isClosed')).image (by fun_prop)

theorem isCompact_frobs {v : FinPlace F} : IsCompact (frobs K ι v) :=
  isCompact_placeSlice

variable {v : FinPlace F} {S : Set (KF K ι)}

lemma goodAt.mono {S' : Set (KF K ι)} (h : goodAt K ι v S) (hs : S ⊆ S') :
    goodAt K ι v S' :=
  fun x hx k hk => hs (h x hx k hk)

theorem goodAt.conjugate (h : goodAt K ι v S) {y : ZF K ι}
    (hz : z ∈ placeSlice K ι v t) (hy : y ∈ placeSlice K ι v t) :
    ∃ k : KF K ι, ∃ e ∈ S, (1, k) * z * (1, k)⁻¹ = (1, e) * y := by
  obtain ⟨rfl, x, hx, hy⟩ := hy
  obtain ⟨k, hk⟩ := exists_conj_mem_DF hz hx
  let a := (1, k) * z * (1, k)⁻¹ * y⁻¹
  have ha : (1, a.2) = a :=
    Prod.ext (by simp [a, show z.1 = y.1 from hz.1]) rfl
  have he : a.2 ∈ S :=
    h x hx a.2 (ha.symm ▸ (x.DF ι).mul_mem hk ((x.DF ι).inv_mem hy))
  exact ⟨k, a.2, he, by rw [ha, show a * y = _ from inv_mul_cancel_right _ _]⟩

theorem isConj_map_placeSlice {G : Type*} [Group G]
    (f : ZF K ι →* G) (h : goodAt K ι v {k | f (1, k) = 1})
    {y : ZF K ι} (hz : z ∈ placeSlice K ι v t) (hy : y ∈ placeSlice K ι v t) :
    IsConj (f z) (f y) := by
  obtain ⟨k, e, he, hy⟩ := h.conjugate hz hy
  change f (1, e) = 1 at he
  rw [isConj_iff]
  refine ⟨f (1, k), ?_⟩
  rw [← map_mul, ← map_inv, ← map_mul, hy, map_mul, he, one_mul]

theorem isConj_map_frobs {G : Type*} [Group G]
    (f : ZF K ι →* G) (h : goodAt K ι v {k | f (1, k) = 1})
    {y : ZF K ι} (hz : z ∈ frobs K ι v) (hy : y ∈ frobs K ι v) :
    IsConj (f z) (f y) :=
  isConj_map_placeSlice f h hz hy

end OAI.NumberTheory.Langlands
