module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Rate

/-!
# Disjointness solves positivity of the resolvent
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Corona

variable (s : Corona L) {f g : Frame L} {T : Finset (Mode L)}


lemma sunny_inner (hf : Sunny f) (hg : Sunny g) : 0 ≤ (⟪f,g⟫_ℂ).re := by
  change 0 ≤ RCLike.re (⟪f,g⟫_ℂ)
  rw [Frame.inner_def,← integral_re (Frame.int_dot f g)]
  exact integral_nonneg fun x => (mul_nonneg (show 0 ≤ conj (f x) from by
    rw [hf.conj_val]; exact hf x) (hg x)).1

lemma disjoint_inner (hd : ∀ x, f x * g x = 0) : ⟪f,g⟫_ℂ = 0 := by
  rw [Frame.inner_def]
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun x => ?_
  rcases mul_eq_zero.mp (hd x) with e | e <;> simp [e]

lemma pressure_contact (ht : Mode.scalar ∈ T) (hf : Sunny f) (hg : Sunny g)
    (hd : ∀ x, f x * g x = 0) (hb : Band (f - g) T) (a) :
    s.pressure a T f g ≤ 0 := by
  obtain ⟨b,h⟩ := g.signal.bdd
  let c := (b:ℂ) • Mode.scalar.e (L := L)
  have k : Band c T := ((Band.single Mode.scalar.facet_e).mono (by simpa)).smul _
  have hw : Sunny (c - g) := by
    intro x
    change 0 ≤ (b:ℂ)*1 - g x
    rw [mul_one,← hg.lift x]
    constructor
    · exact sub_nonneg.mpr (by simpa [hg.norm_val] using h x)
    · simp
  rw [pressure,disjoint_inner hd,Complex.zero_re,mul_zero,zero_add]
  exact s.mist_contacts hw hf hg hd
    (by rw [show c - g + f = c + (f-g) by abel]; exact k.add hb) (by simpa)

lemma negative_part (cg : Continuous g) (rg : star g = g) :
    ∃ n : Frame L, Continuous (⇑n) ∧ Sunny n ∧ Sunny (g + n) ∧ ∀ x, (g+n : Frame L) x * n x = 0 := by
  let u x := (↑(max (-(g x).re) 0) : ℂ)
  have cu : Continuous u := by unfold u; fun_prop
  let n : Frame L := Reading.mk u (compactSignal cu)
    (fun _ _ h => by unfold u; rw [g.same h])
  have real x : (g x).im = 0 := by
    have a := congrArg (fun z : Frame L => (z x).im) rg
    simp at a
    linarith
  refine ⟨n,cu, fun x => ⟨le_max_right ..,rfl⟩, fun x => ?_, fun x => ?_⟩
  · change 0 ≤ g x + u x
    constructor
    · change 0 ≤ (g x).re + max (-(g x).re) 0
      linarith [le_max_left (-(g x).re) 0]
    · simp [u,real]
  · change (g x + u x) * u x = 0
    rcases le_total (-(g x).re) 0 with h | h
    · simp [u,h]
    · exact mul_eq_zero_of_left (by unfold u; rw [max_eq_left h]; apply Complex.ext <;> simp [real]) _

lemma clear {a} (ha : |costStar| < a) (ht : Mode.scalar ∈ T)
    (hf : Band f T) (hg : Band g T)
    (sf : Sunny f) (rg : star g = g)
    (he : ∀ i, (a + s.rate i) • i.facet g = i.facet f) :
    Sunny g := by
  obtain ⟨n,cn,sn,sp,hd⟩ := negative_part hg.trig.continuous rg
  have h := s.pressure_contact ht sp sn hd (by simpa) a
  rw [s.pressure_add_left,s.pressure_solve ht hf hg he] at h
  by_cases e : n = 0
  · simpa [e] using sp
  · exact ((add_pos_of_nonneg_of_pos (sunny_inner sf sn)
      (s.pressure_pos ha ht cn e)).not_ge h).elim

lemma trig_ext (hf : Trig f) (hg : Trig g)
    (he : ∀ i : Mode L, i.facet f = i.facet g) : f = g := by
  obtain ⟨T,hT⟩ := hf
  obtain ⟨U,hU⟩ := hg
  rw [← (hT.mono Finset.subset_union_left (U := T ∪ U)).eq,
    ← (hU.mono Finset.subset_union_right (U := T ∪ U)).eq]
  simp_rw [he]

lemma clear_solution {a} (ha : |costStar| < a) (hf : Trig f) (sf : Sunny f) :
    ∃ g : Frame L, Sunny g ∧ ∀ i : Mode L,
      i.facet g = (a + s.rate i)⁻¹ • i.facet f := by
  obtain ⟨U,u⟩ := hf
  let T := insert Mode.scalar U
  have h := u.mono (U := T) (Finset.subset_insert ..)
  let g := ∑ i ∈ T, (↑((a + s.rate i)⁻¹) : ℂ) • i.facet f
  have e (i : Mode L) : i.facet g = (a + s.rate i)⁻¹ • i.facet f := by
    unfold g
    simp only [map_sum,map_smul]
    rw [Finset.sum_eq_single i]
    · rw [i.idem,Complex.coe_smul]
    · intro j _ ne; rw [i.facet_ne ne.symm,smul_zero]
    · intro hi; rw [i.idem,h.out hi,smul_zero]
  have b : Band g T := by
    unfold Band; simp_rw [e]; unfold g; simp only [Complex.coe_smul]
  have r : star g = g := by
    apply trig_ext b.trig.star b.trig
    suffices ∀ i : Mode L, i.twin.facet (star g) = i.twin.facet g from
      fun i => by simpa using this i.twin
    intro i
    rw [i.twin_facet,e,e,star_smul, ← i.twin_facet,sf.fixed,s.rate_twin]
    simp
  refine ⟨g,s.clear ha (Finset.mem_insert_self ..) h b sf r (fun i => ?_),e⟩
  rw [e,smul_inv_smul₀ (s.rate_den ha i).ne']

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
