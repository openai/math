module

public import OAI.NumberTheory.Transcendence.Groups.Affine.CartierTest
public import OAI.NumberTheory.Transcendence.Groups.Group.Regular
public import OAI.NumberTheory.Transcendence.Groups.Affine.CartierReduced

/-!
# Cartier for subgroup and coset ideals

If solutions of an ideal on an affine group are closed under multiplication for all
complex algebras, the ideal is radical. Likewise for the ternary operation
`(x,y,z) ↦ x y⁻¹ z`, covering cosets/torsors.

We phrase the assumptions as `MulStableIdeal` and `HeapIdeal`. Unity/nonemptiness need
not be assumed. Even the ambient group need not be affine (just that the coordinate ring
is of finite type).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set
open scoped TensorProduct


variable {X Y Z : Type} [Preaffine X] [Preaffine Y] [Preaffine Z]
variable {A B C : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [CommRing C] [Algebra ℂ C]

section

variable [Group X] [RegularMul X]

/-- Solutions of the ideal are closed under multiplication. -/
structure MulStableIdeal (I : Ideal (coords X)) : Prop where
  mul₀ {S : Type} [CommRing S] [Algebra ℂ S] {x y : TestPoint X S} :
    x.Solves I → y.Solves I → (x*y).Solves I

variable [RegularInv X]

/-- Solutions of the ideal are closed under the ternary operation. -/
structure HeapIdeal (I : Ideal (coords X)) : Prop where
  heap₀ {S : Type} [CommRing S] [Algebra ℂ S] {x y z : TestPoint X S} :
    x.Solves I → y.Solves I → z.Solves I → (x*y⁻¹*z).Solves I

end

open TestPoint

variable {I J : Ideal (coords X)}

theorem TestPoint.post_universal_injective {φ ψ : coords X ⧸ I →ₐ[ℂ] A}
    (h : (universal I).post φ = (universal I).post ψ) :
    φ = ψ :=
  Ideal.Quotient.algHom_ext ℂ (congrArg hom h)

/-! ## Reducedness from heap closure -/

section

open Cartier TrivSqZeroExt
open scoped DualNumber

variable [Group X] [RegularMul X] [RegularInv X]

private theorem HeapIdeal.liftable (hI : HeapIdeal I)
    {R : Type} [CommRing R] [Algebra ℂ R] {p : TestPoint X R} (hp : p.Solves I)
    (hu : ∀ (S : Type) [CommRing S] [Algebra ℂ S] (q : TestPoint X S),
      q.Solves I → ∃ φ : R →ₐ[ℂ] S, p.post φ = q)
    (hinj : ∀ (S : Type) [CommRing S] [Algebra ℂ S] {φ ψ : R →ₐ[ℂ] S},
      p.post φ = p.post ψ → φ = ψ)
    (e : R →ₐ[ℂ] ℂ) : Liftable (K := ℂ) (A := R) e := by
  intro d hd
  let i := Algebra.ofId ℂ R
  let x : R →ₐ[ℂ] R[ε] := (duals i).comp d
  let z := inlAlgHom ℂ R R
  let y := z.comp (i.comp e)
  let t := ((p.post x) * (p.post y)⁻¹) * (p.post z)
  have ht : t.Solves I := hI.heap₀ (hp.post x) (hp.post y) (hp.post z)
  obtain ⟨D,hD⟩ := hu _ _ ht
  refine ⟨D, ?_, ?_⟩
  · let f := fstHom ℂ R R
    have hxy : f.comp x = f.comp y :=
      congrArg i.comp hd
    have hz : f.comp z = AlgHom.id ℂ R := rfl
    apply hinj
    change p.post (f.comp _) = _
    rw [← post_post, hD]
    simp [t, post_post, hxy, hz]
  · have hei (c : ℂ) : e (i c) = c := e.commutes _
    have hx : (duals e).comp x = d := by
      apply AlgHom.ext
      intro r
      exact TrivSqZeroExt.ext (hei (d r).fst) (hei (d r).snd)
    have hyz : (duals e).comp y = (duals e).comp z := by
      apply AlgHom.ext
      intro r
      exact TrivSqZeroExt.ext (hei (e r)) rfl
    apply hinj
    rw [← post_post, hD]
    simp [t, post_post, hx, hyz]

/-- Cartier theorem for a torsor/coset ideal. -/
theorem HeapIdeal.isRadical [ZFiniteType X] (hI : HeapIdeal I) : I.IsRadical :=
  I.isRadical_iff_quotient_reduced.mpr (Cartier.reduced (K := ℂ) (A := coords X ⧸ I)
    (hI.liftable (R := coords X ⧸ I) (solves_universal I)
      (fun _ _ _ _ h => ⟨h.lift,h.post_lift⟩)
      (fun _ _ _ => post_universal_injective)))

theorem HeapIdeal.vanishingIdeal [Affine X] (hI : HeapIdeal I) :
    vanishingIdeal (zeroLocus I) = I :=
  (vanishingIdeal_zeroLocus I).trans hI.isRadical.radical

end

/-! ## The multiplicative case

Upgrade closure under multiplication to full subgroup closure (when nonempty). The
Noetherian argument is run on the product solution set and the regular automorphism
`(x,y) ↦ (x,xy)`.
-/

private theorem pull_identity {f g : X → X} (hf : Regular f) (hg : Regular g)
    (h : Function.LeftInverse g f) (I : Ideal (coords X)) :
    (I.map hg.pull).map hf.pull = I := by
  apply eq_of_solves
  intro S _ _ p
  have he : (p.map hf).map hg = p := by
    rw [map_map]
    exact map_congr (hg := regular_id) p h
  rw [solves_map hf, solves_map hg, he]

private theorem pull_eq_of_le [ZFiniteType X] {f g : X → X}
    (hf : Regular f) (hg : Regular g)
    (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f)
    (h : I.map hf.pull ≤ I) :
    I.map hf.pull = I := by
  induction I using (wellFounded_gt (α := Ideal (coords X))).induction with
  | h I ih =>
    have h' : I ≤ I.map hg.pull := by
      calc I = (I.map hf.pull).map hg.pull := (pull_identity hg hf hr _).symm
           _ ≤ I.map hg.pull := Ideal.map_mono h
    rcases h'.eq_or_lt with he|hlt
    · nth_rw 1 [he]
      exact pull_identity hf hg hl _
    · have he := ih _ hlt (by rw [pull_identity hf hg hl]; exact h')
      rw [pull_identity hf hg hl] at he
      exact (hlt.ne he).elim

section

variable [Group X] [RegularMul X] [RegularInv X] [ZFiniteType X]

theorem MulStableIdeal.mul_iff (hI : MulStableIdeal I)
    {x y : TestPoint X A} (hx : x.Solves I) :
    (x*y).Solves I ↔ y.Solves I := by
  have hf : Regular (fun p : X × X => (p.1, p.1 * p.2)) := by fun_prop
  have hg : Regular (fun p : X × X => (p.1, p.1⁻¹ * p.2)) := by fun_prop
  let J : Ideal (coords (X × X)) :=
    I.map regular_fst.pull ⊔ I.map regular_snd.pull
  have he : J.map hf.pull = J := by
    apply pull_eq_of_le hf hg (by intro; simp) (by intro; simp)
    apply le_of_solves
    intro S _ _ p
    rw [solves_map hf]
    simp only [J, solves_sup, solves_map]
    intro h
    refine ⟨h.1,?_⟩
    have hm := hI.mul₀ h.1 h.2
    rw [← map_mul_fn regular_fst regular_snd] at hm
    exact hm
  have h : (x.pair y).Solves (J.map hf.pull) ↔ (x.pair y).Solves J := by rw [he]
  rw [solves_map hf] at h
  have hp : (x.pair y).map hf = x.pair (x*y) := by
    change (x.pair y).map (regular_fst.prodMk regular_mul) = _
    rw [map_prodMk regular_fst regular_mul, fst_pair]
    rfl
  rw [hp] at h
  simpa [J, solves_sup, solves_map, hx] using h

theorem MulStableIdeal.mul (hI : MulStableIdeal I)
    {x y : TestPoint X A} (hx : x.Solves I) (hy : y.Solves I) :
    (x*y).Solves I := (hI.mul_iff hx).mpr hy

theorem MulStableIdeal.one_of_solves (hI : MulStableIdeal I)
    {x : TestPoint X A} (hx : x.Solves I) :
    (1 : TestPoint X A).Solves I := by
  rwa [← hI.mul_iff hx, mul_one]

theorem MulStableIdeal.inv (hI : MulStableIdeal I)
    {x : TestPoint X A} (hx : x.Solves I) :
    (x⁻¹).Solves I := by
  rw [← hI.mul_iff hx, mul_inv_cancel]
  exact hI.one_of_solves hx

theorem MulStableIdeal.heapIdeal (hI : MulStableIdeal I) : HeapIdeal I where
  heap₀ hx hy hz := hI.mul (hI.mul hx (hI.inv hy)) hz

/-- Cartier theorem for subgroup/semigroup ideals. -/
theorem MulStableIdeal.isRadical (hI : MulStableIdeal I) : I.IsRadical :=
  hI.heapIdeal.isRadical

theorem cartierIdeal (I : Ideal (coords X))
    (h : ∀ (S : Type) [CommRing S] [Algebra ℂ S] {x y : TestPoint X S},
      x.Solves I → y.Solves I → (x*y).Solves I) :
    I.IsRadical :=
  MulStableIdeal.isRadical ⟨fun {_} _ _ => h _⟩

end

/-! ## Operations -/

section

variable [Group X] [RegularMul X]

theorem MulStableIdeal.sup (hI : MulStableIdeal I) (hJ : MulStableIdeal J) :
    MulStableIdeal (I ⊔ J) where
  mul₀ := by
    intro S _ _ x y
    simp only [solves_sup]
    exact fun hx hy => ⟨hI.mul₀ hx.1 hy.1, hJ.mul₀ hx.2 hy.2⟩

theorem mulStableIdeal_iSup {ι : Sort*} {u : ι → Ideal (coords X)}
    (h : ∀ i, MulStableIdeal (u i)) : MulStableIdeal (⨆ i, u i) where
  mul₀ := by
    intro S _ _ x y
    simp only [solves_iSup]
    exact fun hx hy i => (h i).mul₀ (hx i) (hy i)

theorem MulStableIdeal.map [Group Y] [RegularMul Y] {f : Y →* X}
    (hI : MulStableIdeal I) (hf : Regular f) :
    MulStableIdeal (I.map hf.pull) where
  mul₀ := by
    intro S _ _ x y
    simp only [solves_map, map_mul_hom hf]
    exact hI.mul₀

variable [RegularInv X]

theorem HeapIdeal.sup (hI : HeapIdeal I) (hJ : HeapIdeal J) :
    HeapIdeal (I ⊔ J) where
  heap₀ := by
    intro S _ _ x y z
    simp only [solves_sup]
    exact fun hx hy hz => ⟨hI.heap₀ hx.1 hy.1 hz.1, hJ.heap₀ hx.2 hy.2 hz.2⟩

theorem heapIdeal_iSup {ι : Sort*} {u : ι → Ideal (coords X)}
    (h : ∀ i, HeapIdeal (u i)) : HeapIdeal (⨆ i, u i) where
  heap₀ := by
    intro S _ _ x y z
    simp only [solves_iSup]
    exact fun hx hy hz i => (h i).heap₀ (hx i) (hy i) (hz i)

theorem TestPoint.map_heap_fn {f g h : Y → X} (hf : Regular f) (hg : Regular g)
    (hh : Regular h) (p : TestPoint Y A) :
    p.map ((hf.mul hg.inv).mul hh) = p.map hf * (p.map hg)⁻¹ * p.map hh := by
  rw [map_mul_fn (hf.mul hg.inv) hh, map_mul_fn hf hg.inv]
  rfl

theorem TestPoint.map_heap [Group Y] [RegularMul Y] [RegularInv Y]
    {f : Y → X} (hf : Regular f) (h : ∀ x y z, f (x*y⁻¹*z) = f x * (f y)⁻¹ * f z)
    (x y z : TestPoint Y A) :
    (x * y⁻¹ * z).map hf = x.map hf * (y.map hf)⁻¹ * z.map hf := by
  have ha : Regular (fun p : Y × Y × Y => p.1) := regular_fst
  have hb := regular_fst.comp (regular_snd (X := Y) (Y := Y × Y))
  have hc := regular_snd.comp (regular_snd (X := Y) (Y := Y × Y))
  let p := x.pair (y.pair z)
  have e : p.map (hf.comp ((ha.mul hb.inv).mul hc)) =
      p.map (((hf.comp ha).mul (hf.comp hb).inv).mul (hf.comp hc)) :=
    map_congr _ fun _ => h _ _ _
  rw [← map_map ((ha.mul hb.inv).mul hc) hf, map_heap_fn ha hb hc,
    map_heap_fn (hf.comp ha) (hf.comp hb) (hf.comp hc), ← map_map ha hf,
    ← map_map hb hf, ← map_map hc hf,
    ← map_map regular_snd regular_fst, ← map_map regular_snd regular_snd] at e
  dsimp only [p] at e
  rwa [fst_pair, snd_pair, fst_pair, snd_pair] at e

theorem HeapIdeal.map_of [Group Y] [RegularMul Y] [RegularInv Y] {f : Y → X}
    (hI : HeapIdeal I) (hf : Regular f)
    (h : ∀ x y z, f (x*y⁻¹*z) = f x * (f y)⁻¹ * f z) :
    HeapIdeal (I.map hf.pull) where
  heap₀ := by
    intro S _ _ x y z
    simp only [solves_map, map_heap hf h]
    exact hI.heap₀

theorem HeapIdeal.map [Group Y] [RegularMul Y] [RegularInv Y] {f : Y →* X}
    (hI : HeapIdeal I) (hf : Regular f) :
    HeapIdeal (I.map hf.pull) :=
  hI.map_of hf (by intros; simp)

theorem HeapIdeal.mulStableIdeal (hI : HeapIdeal I) (h : 1 ∈ zeroLocus I) :
    MulStableIdeal I where
  mul₀ := by
    intro S _ _ x y hx hy
    simpa using hI.heap₀ hx (solves_of h) hy

end

/-! ## Characterization -/

section

variable [Group X] [RegularMul X]

theorem mulStableIdeal_vanishingIdeal {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, x*y ∈ s) :
    MulStableIdeal (vanishingIdeal s) where
  mul₀ := by
    intro S _ _ x y
    simp only [solves_vanishingIdeal]
    rintro ⟨x,rfl⟩ ⟨y,rfl⟩
    have hp : Regular (fun p : s × s => (⟨p.1.val * p.2.val, h _ p.1.prop _ p.2.prop⟩ : s)) :=
      regular_subtype_iff.mpr <|
        (regular_subtype_val.comp regular_fst).mul (regular_subtype_val.comp regular_snd)
    refine ⟨(x.pair y).map hp, ?_⟩
    change (x.pair y).map ((regular_subtype_val.comp regular_fst).mul
      (regular_subtype_val.comp regular_snd)) = _
    rw [map_mul_fn (regular_subtype_val.comp regular_fst) (regular_subtype_val.comp regular_snd),
      ← map_map regular_fst regular_subtype_val, ← map_map regular_snd regular_subtype_val,
      fst_pair, snd_pair]

theorem mulStableIdeal_subgroup (H : Subgroup X) : MulStableIdeal (vanishingIdeal (H : Set X)) :=
  mulStableIdeal_vanishingIdeal (fun _ hx _ hy => H.mul_mem hx hy)

theorem MulStableIdeal.mul_mem (hI : MulStableIdeal I) {x y : X}
    (hx : x ∈ zeroLocus I) (hy : y ∈ zeroLocus I) : x*y ∈ zeroLocus I := by
  rw [← solves_of_complex, of_mul]
  exact hI.mul₀ (solves_of hx) (solves_of hy)

variable [RegularInv X]

theorem solves_heap_vanishingIdeal {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x*y⁻¹*z ∈ s)
    {x y z : TestPoint X A} :
    x.Solves (vanishingIdeal s) → y.Solves (vanishingIdeal s) →
    z.Solves (vanishingIdeal s) → (x*y⁻¹*z).Solves (vanishingIdeal s) := by
  simp only [solves_vanishingIdeal]
  rintro ⟨x,rfl⟩ ⟨y,rfl⟩ ⟨z,rfl⟩
  have ha := regular_subtype_val.comp (regular_fst (X := s) (Y := s × s))
  have hb := regular_subtype_val.comp (regular_fst.comp (regular_snd (X := s) (Y := s × s)))
  have hc := regular_subtype_val.comp (regular_snd.comp (regular_snd (X := s) (Y := s × s)))
  have ht : Regular (fun p : s × s × s =>
      (⟨p.1.val * p.2.1.val⁻¹ * p.2.2.val, h _ p.1.prop _ p.2.1.prop _ p.2.2.prop⟩ : s)) :=
    regular_subtype_iff.mpr ((ha.mul hb.inv).mul hc)
  refine ⟨(x.pair (y.pair z)).map ht, ?_⟩
  change (x.pair (y.pair z)).map ((ha.mul hb.inv).mul hc) = _
  rw [map_heap_fn ha hb hc, ← map_map regular_fst regular_subtype_val,
    ← map_map (regular_fst.comp regular_snd) regular_subtype_val,
    ← map_map (regular_snd.comp regular_snd) regular_subtype_val,
    ← map_map regular_snd regular_fst, ← map_map regular_snd regular_snd,
    fst_pair, snd_pair, fst_pair, snd_pair]

theorem heapIdeal_vanishingIdeal {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x*y⁻¹*z ∈ s) :
    HeapIdeal (vanishingIdeal s) where
  heap₀ := solves_heap_vanishingIdeal h

theorem HeapIdeal.heap_mem (hI : HeapIdeal I) {x y z : X} (hx : x ∈ zeroLocus I)
    (hy : y ∈ zeroLocus I) (hz : z ∈ zeroLocus I) :
    x*y⁻¹*z ∈ zeroLocus I := by
  rw [← solves_of_complex, of_mul, of_mul, of_inv]
  exact hI.heap₀ (solves_of hx) (solves_of hy) (solves_of hz)

theorem MulStableIdeal.inv_mem [ZFiniteType X] (hI : MulStableIdeal I) {x : X}
    (hx : x ∈ zeroLocus I) : x⁻¹ ∈ zeroLocus I := by
  rw [← solves_of_complex, of_inv]
  exact hI.inv (solves_of hx)

theorem MulStableIdeal.one [ZFiniteType X] (hI : MulStableIdeal I) (hne : I ≠ ⊤) :
    (1 : TestPoint X A).Solves I := by
  have : Nontrivial (coords X ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
  apply solves_of
  have := hI.one_of_solves (solves_universal I)
  rw [← of_one, solves_iff] at this
  intro f hf
  exact (algebraMap ℂ (coords X ⧸ I)).injective ((this f hf).trans (map_zero _).symm)

variable [Affine X]

theorem HeapIdeal.heap (hI : HeapIdeal I) {x y z : TestPoint X A} :
    x.Solves I → y.Solves I → z.Solves I → (x*y⁻¹*z).Solves I := by
  rw [← hI.vanishingIdeal]
  exact solves_heap_vanishingIdeal fun _ hx _ hy _ hz => hI.heap_mem hx hy hz

theorem MulStableIdeal.vanishingIdeal (hI : MulStableIdeal I) :
    vanishingIdeal (zeroLocus I) = I := hI.heapIdeal.vanishingIdeal

theorem HeapIdeal.solves_iff (hI : HeapIdeal I) {x : TestPoint X A} :
    x.Solves I ↔ ∃ p : TestPoint (zeroLocus I) A, p.map regular_subtype_val = x := by
  rw [← solves_vanishingIdeal, hI.vanishingIdeal]

theorem HeapIdeal.le_iff (hI : HeapIdeal I) : J ≤ I ↔ zeroLocus I ⊆ zeroLocus J := by
  rw [← le_vanishingIdeal_iff, hI.vanishingIdeal]

theorem HeapIdeal.mem_iff (hI : HeapIdeal I) {f : coords X} :
    f ∈ I ↔ ∀ x ∈ zeroLocus I, f.val x = 0 := by
  rw [← mem_vanishingIdeal, hI.vanishingIdeal]

theorem HeapIdeal.ext (hI : HeapIdeal I) (hJ : HeapIdeal J)
    (h : zeroLocus I = zeroLocus J) : I = J :=
  le_antisymm (hJ.le_iff.mpr h.ge) (hI.le_iff.mpr h.le)

theorem HeapIdeal.vanishingIdeal_iInter {ι : Sort*} {u : ι → Ideal (coords X)}
    (h : ∀ i, HeapIdeal (u i)) :
    Groups.vanishingIdeal (⋂ i, zeroLocus (u i)) = ⨆ i, u i := by
  convert (heapIdeal_iSup h).vanishingIdeal using 2
  ext
  simp [mem_zeroLocus_iff, iSup_le_iff]

theorem vanishingIdeal_inf_subgroup {G H : Subgroup X}
    (hG : ZClosed (G : Set X)) (hH : ZClosed (H : Set X)) :
    vanishingIdeal ((G ⊓ H : Subgroup X) : Set X) =
      vanishingIdeal (G : Set X) ⊔ vanishingIdeal (H : Set X) := by
  have := ((mulStableIdeal_subgroup G).sup (mulStableIdeal_subgroup H)).vanishingIdeal
  rwa [zeroLocus_sup, zeroLocus_vanishingIdeal, zeroLocus_vanishingIdeal,
    hG.zClosure_eq, hH.zClosure_eq] at this

end

end OAI.NumberTheory.Transcendence.Groups
