module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Dimension
public import OAI.NumberTheory.Transcendence.Groups.Affine.Null

/-!
# Fiber dimension

For images of a constructible set under a regular map, we give dimension
inequalities using upper or lower bounds on dimensions of relevant fibers.
For the lower bound on the dimension of the source, the source set need not
be constructible.

We also prove the generic fiber dimension formula in the irreducible
constructible case. The proof uses projection onto a selection of coordinates
and Chevalley's theorem, not height theory.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set

variable {X Y : Type} [Preaffine X] [Preaffine Y]
variable [ZFiniteType Y] {s : Set X} {f : X → Y} {n : ℕ}

/-- A relevant family of fibers of dimension at least n gives
a dimension lower bound. -/
theorem Regular.zdim_add_le [ZFiniteType X] (hf : Regular f)
    {t : Set Y} (ht : t.Nonempty)
    (hi : t ⊆ f '' s) (h : ∀ y ∈ t, n ≤ zdim (s ∩ f ⁻¹' {y})) :
    zdim t + n ≤ zdim s := by
  obtain ⟨m,p,hp⟩ := exists_zInducing_fin X
  let g (e : Fin n → Fin m) (x : X) := p x ∘ e
  have rg e : Regular (g e) := regular_pi_iff.mpr fun i => hp.regular.apply (e i)
  let v (e : Fin n → Fin m) := zClosure ((fun x => (f x, g e x)) '' s)
  have sub : t ×ˢ (univ : Set (Fin n → ℂ)) ⊆ ⋃ e, v e := by
    rintro ⟨y,z⟩ ⟨hy,-⟩
    obtain ⟨x,hx,hxy⟩ := hi hy
    obtain ⟨e,he⟩ := (hp.exists_projection_iff (s := s ∩ f ⁻¹' {y})).mpr ⟨⟨x,hx,hxy⟩,h y hy⟩
    refine mem_iUnion.mpr ⟨e, ?_⟩
    have r : Regular (fun z : Fin n → ℂ => (y,z)) := regular_const.prodMk regular_id
    refine r.mapsTo_zClosure ?_ (he.ge (mem_univ z))
    rintro _ ⟨x',⟨hx',hxy'⟩,rfl⟩
    exact ⟨x',hx',Prod.ext hxy' rfl⟩
  have d := (zdim_mono sub).trans (zdim_iUnion_le (n := zdim s)
    (fun e => zdim_zClosure.trans_le (hf.prodMk (rg e)).zdim_image_le))
  rwa [zdim_prod ht univ_nonempty, zdim_univ_pi_complex, Nat.card_fin] at d

theorem Regular.zdim_image_add_le [ZFiniteType X] (hf : Regular f)
    (hs : s.Nonempty) (h : ∀ y ∈ f '' s, n ≤ zdim (s ∩ f ⁻¹' {y})) :
    zdim (f '' s) + n ≤ zdim s :=
  hf.zdim_add_le (hs.image f) (Subset.refl _) h

/-- Relative projection: if n is at most the dimension difference,
there are n extra coordinates such that the combined map is dominant
onto the image times affine n-space. -/
theorem Regular.exists_relative_projection [ZFiniteType X]
    (hf : Regular f) (hs : ZIrreducible s) (h : zdim (f '' s) + n ≤ zdim s) :
    ∃ g : X → Fin n → ℂ, Regular g ∧
      (f '' s) ×ˢ univ ⊆ zClosure ((fun x => (f x, g x)) '' s) := by
  have hi := hs.image hf
  let d := zdim (f '' s)
  obtain ⟨p,hp,hd⟩ := exists_regular_dense hi.nonempty
  obtain ⟨m,q,hq⟩ := exists_zInducing_fin X
  obtain ⟨e,he⟩ := hs.exists_extend_projection (hp.comp hf)
    (by simpa only [image_comp]) hq (n := n)
    (by rwa [Nat.card_fin, add_comm])
  let g (x : X) := q x ∘ e
  refine ⟨g, regular_pi_iff.mpr (fun _ => hq.regular.apply _),
    (hi.prod zIrreducible_univ_pi_complex).subset_zClosure_of_zdim_le
      ?_ (hs.nonempty.image _) ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨mem_image_of_mem _ hx, trivial⟩
  · rw [zdim_prod hi.nonempty univ_nonempty, zdim_univ_pi_complex, Nat.card_fin]
    have r : Regular (fun a : Y × (Fin n → ℂ) => Sum.elim a.2 (p a.1)) :=
      zInducing_sumElim.regular.comp (regular_snd.prodMk (hp.comp regular_fst))
    have hcard : Nat.card (Fin n ⊕ Fin d) = d + n := by
      rw [Nat.card_sum, Nat.card_fin, Nat.card_fin, add_comm]
    exact hcard.ge.trans (r.card_le_zdim (by rw [image_image]; exact he))

section

variable [Affine X] [ZSeparated Y]

private theorem lower
    (hf : Regular f) (hs : ZConstructible s)
    (hi : ZIrreducible s) (h : zdim (f '' s) + n ≤ zdim s) :
    ∃ u : Set Y, ZOpen u ∧ ((f '' s) ∩ u).Nonempty ∧
      ∀ y ∈ (f '' s) ∩ u, n ≤ zdim (s ∩ f ⁻¹' {y}) := by
  obtain ⟨g,hg,hd⟩ := hf.exists_relative_projection hi h
  obtain ⟨v,hv,hsub,hcl⟩ := (hs.image (hf.prodMk hg)).exists_relative_dense_open
    (t := (f '' s) ×ˢ univ) (image_subset_iff.mpr fun x hx => ⟨mem_image_of_mem _ hx,trivial⟩) hd
  refine ⟨_,hv.image_fst, ?_, ?_⟩
  · obtain ⟨a,⟨ha,-⟩,hv⟩ := zClosure_nonempty.mp
      (((hi.nonempty.image f).prod univ_nonempty).mono hcl)
    exact ⟨_,ha,mem_image_of_mem _ hv⟩
  · rintro y ⟨hy,⟨⟨_,z⟩,hz,rfl⟩⟩
    rename_i y
    change n ≤ zdim (s ∩ f ⁻¹' {y})
    have ho : ZOpen {w | (y,w) ∈ v} :=
      hv.preimage (regular_const.prodMk regular_id)
    have d := zIrreducible_univ_pi_complex.zClosure_inter ho ⟨z,trivial,hz⟩
    rw [univ_inter, zClosure_univ] at d
    refine (Nat.card_fin n).ge.trans (hg.card_le_zdim
      (univ_subset_iff.mp (d.ge.trans (zClosure_mono ?_))))
    intro w hw
    obtain ⟨x,hx,e⟩ := hsub (show (y,w) ∈ _ from ⟨⟨hy,trivial⟩,hw⟩)
    exact ⟨x,⟨hx,congrArg Prod.fst e⟩,congrArg Prod.snd e⟩

/-- Fiber dimension formula at general points of the image. -/
theorem Regular.zdim_fiber_generic (hf : Regular f) (hs : ZConstructible s)
    (hi : ZIrreducible s) :
    ∃ u : Set Y, ZOpen u ∧ ((f '' s) ∩ u).Nonempty ∧
      ∀ y ∈ (f '' s) ∩ u, zdim (f '' s) + zdim (s ∩ f ⁻¹' {y}) = zdim s := by
  let d := zdim s - zdim (f '' s)
  have hd : zdim (f '' s) + d = zdim s := Nat.add_sub_of_le hf.zdim_image_le
  obtain ⟨u, hu, hnu, hlo⟩ := lower hf hs hi hd.le
  let t := {y ∈ f '' s | d + 1 ≤ zdim (s ∩ f ⁻¹' {y})}
  have ht : t ⊆ f '' s := fun _ hy => hy.1
  refine ⟨u \ zClosure t, hu.sdiff zClosed_zClosure, ?_, ?_⟩
  · by_contra hn
    have sub : (f '' s) ∩ u ⊆ zClosure t :=
      fun y hy => by_contra fun h => hn ⟨y,hy.1,hy.2,h⟩
    have e : zdim ((f '' s) ∩ u) = zdim (f '' s) := by
      rw [← zdim_zClosure, (hi.image hf).zClosure_inter hu hnu, zdim_zClosure]
    have le : zdim t + (d + 1) ≤ zdim s :=
      hf.zdim_add_le (zClosure_nonempty.mp (hnu.mono sub)) ht (fun _ h => h.2)
    have := zdim_le_of_subset_zClosure sub
    omega
  · rintro y ⟨hy,huy,hyt⟩
    have nb : ¬ d + 1 ≤ zdim (s ∩ f ⁻¹' {y}) :=
      fun h => hyt (subset_zClosure ⟨hy,h⟩)
    have := hlo y ⟨hy,huy⟩
    omega

omit [Affine X] in
theorem ZIsComponent.zConstructible [ZFiniteType X] {t : Set X} (ht : ZIsComponent t s)
    (hs : ZConstructible s) :
    ZConstructible t := by
  have hi : ZIrreducible (s ∩ zClosure t) := by
    rw [← zIrreducible_zClosure_iff, Set.Subset.antisymm
      (zClosure_minimal inter_subset_right zClosed_zClosure)
      (zClosure_mono (subset_inter ht.subset subset_zClosure))]
    exact ht.irreducible.zClosure
  rw [ht.eq hi inter_subset_left (subset_inter ht.subset subset_zClosure)]
  exact hs.inter zClosed_zClosure.zConstructible

theorem Regular.zdim_le_image_add (hf : Regular f) (hs : ZConstructible s)
    (h : ∀ y ∈ f '' s, zdim (s ∩ f ⁻¹' {y}) ≤ n) :
    zdim s ≤ zdim (f '' s) + n := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp
  obtain ⟨t,ht,e⟩ := exists_component_zdim_eq hn
  obtain ⟨u,-,⟨y,hy⟩,hu⟩ := hf.zdim_fiber_generic (ht.zConstructible hs) ht.irreducible
  have sub := image_mono (f := f) ht.subset
  calc zdim s
    _ = zdim t := e.symm
    _ = _ := (hu y hy).symm
    _ ≤ _ := Nat.add_le_add (zdim_mono sub)
      ((zdim_mono (inter_subset_inter_left _ ht.subset)).trans (h y (sub hy.1)))

theorem Regular.zdim_eq_image_add (hf : Regular f) (hs : ZConstructible s)
    (hne : s.Nonempty) (h : ∀ y ∈ f '' s, zdim (s ∩ f ⁻¹' {y}) = n) :
    zdim s = zdim (f '' s) + n :=
  le_antisymm (hf.zdim_le_image_add hs fun _ hy => (h _ hy).le)
    (hf.zdim_image_add_le hne fun _ hy => (h _ hy).ge)

theorem Regular.zdim_image_of_finite (hf : Regular f) (hs : ZConstructible s)
    (h : ∀ y ∈ f '' s, (s ∩ f ⁻¹' {y}).Finite) :
    zdim (f '' s) = zdim s :=
  le_antisymm hf.zdim_image_le ((hf.zdim_le_image_add hs fun _ hy =>
    (zdim_eq_zero_iff.mpr (h _ hy)).le).trans_eq (Nat.add_zero _))

theorem Regular.zdim_image_of_injOn (hf : Regular f) (hs : ZConstructible s)
    (h : InjOn f s) : zdim (f '' s) = zdim s :=
  hf.zdim_image_of_finite hs fun _ _ =>
    (show Set.Subsingleton _ from fun _ hx _ hy => h hx.1 hy.1
      ((mem_singleton_iff.mp hx.2).trans (mem_singleton_iff.mp hy.2).symm)).finite

theorem Regular.zdim_range_of_injective (hf : Regular f)
    (h : Function.Injective f) :
    zdim (range f) = zdim (univ : Set X) := by
  rw [← image_univ]
  exact hf.zdim_image_of_injOn zConstructible_univ h.injOn

theorem Regular.zdim_image_of_injective (hf : Regular f) (h : Function.Injective f) :
    zdim (f '' s) = zdim s := by
  rw [← zdim_zClosure, ← hf.zClosure_image_zClosure, zdim_zClosure,
    hf.zdim_image_of_injOn zClosed_zClosure.zConstructible h.injOn, zdim_zClosure]

theorem PrincipalChart.zdim_eq {d : Y → ℂ} [Nonempty X] (hf : PrincipalChart f d)
    (hi : ZIrreducible (univ : Set Y)) :
    zdim (univ : Set X) = zdim (univ : Set Y) := by
  have ho : ZOpen (Set.range f) := by
    rw [hf.range]
    exact hf.regular_d.zOpen_ne_zero
  have e := hi.zClosure_inter ho (by rw [univ_inter]; exact range_nonempty _)
  rw [univ_inter, zClosure_univ] at e
  rw [← hf.regular.zdim_range_of_injective hf.injective, ← zdim_zClosure, e]

end

open Matrix

theorem zdim_univ_complex : zdim (univ : Set ℂ) = 1 := by
  rw [zdim_univ, ← polyEquivCoords.trdeg_eq, Polynomial.trdeg_of_isDomain, map_one]

theorem zdim_univ_units : zdim (univ : Set ℂˣ) = 1 :=
  (principalChart_units.zdim_eq zIrreducible_univ_complex).trans zdim_univ_complex

theorem zdim_univ_matrix {m p : Type} :
    zdim (univ : Set (Matrix m p ℂ)) = Nat.card m * Nat.card p := by
  let g (A : Matrix m p ℂ) (ij : m × p) := A ij.1 ij.2
  let h (x : m × p → ℂ) := Matrix.of (fun i j => x (i,j))
  have rg : Regular g := regular_pi_iff.mpr fun _ => regular_matrix_iff.mp regular_id _ _
  have rh : Regular h := regular_matrix_iff.mpr fun _ _ => regular_apply _
  have hg := rg.zInducing_of_leftInverse rh (fun _ => rfl)
  have surj : Function.Surjective g := fun x => ⟨h x,rfl⟩
  rw [hg.zdim_eq (by rw [surj.range_eq, zClosure_univ]), zdim_univ_pi_complex, Nat.card_prod]

theorem zdim_univ_GL {m : Type} [Fintype m] [DecidableEq m] :
    zdim (univ : Set (GL m ℂ)) = Fintype.card m ^ 2 := by
  rw [principalChart_GL.zdim_eq zIrreducible_univ_matrix,
    zdim_univ_matrix, Nat.card_eq_fintype_card, pow_two]

end OAI.NumberTheory.Transcendence.Groups
