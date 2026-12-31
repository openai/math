module

public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Sheets

import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.NumberTheory.Langlands.AG.QC.TensorHom
import OAI.NumberTheory.Langlands.FiniteProjective.LinearMap

/-!
# Off fixed locus

At nonfixed fields U and FU are different, hence maps from U towards
H/FU are nonzero. Use this to get the missing plane (sum or intersection)
by rank arguments over all bases.
-/

@[expose] public section
noncomputable section
open CategoryTheory Function
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open AG Space

variable {k : Type} [Field k] {A B C : CommAlgCat.{0} k}
    {q n i j : ℕ}
    {X : Space k}

namespace Away

section K
variable {K M N : Type} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {f : M →ₗ[K] N}

lemma onto (h : HasRank K N 1) (nz : f ≠ 0) : Surjective f := by
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! he
    exact nz (LinearMap.ext he)
  exact LinearMap.range_eq_top.mp (top_unique
    ((finrank_eq_one_iff_of_nonzero _ hx).mp h.finrank |>.ge.trans
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨x,rfl⟩)))

lemma leftInv (h : HasRank K M 1) (nz : f ≠ 0) : ∃ g, g ∘ₗ f = LinearMap.id := by
  apply LinearMap.exists_leftInverse_of_injective
  refine eq_bot_iff.mpr (fun x hx => ?_)
  change x = 0; by_contra he
  exact nz (LinearMap.ker_eq_top.mp (top_unique
    ((finrank_eq_one_iff_of_nonzero _ he).mp h.finrank |>.ge.trans
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hx))))

end K

section
variable {M N : QC X} {f : M ⟶ N} {s : Set X.Pt} {x : X A}

def Nowhere (f : M ⟶ N) (s : Set X.Pt) : Prop :=
  ∀ {B : CommAlgCat.{0} k} (x : X B) (p), point x p ∈ s → f.appL x ≠ 0

lemma surj (hf : Nowhere f s) (hx : ∀ p, point x p ∈ s)
    (hn : N.HasRank 1) : Surjective (f.appL x) := by
  have h : s ⊆ QC.surjLocus f := by
    intro z
    induction z using Pt.inductionField with
    | point K y =>
      exact fun hy => (QC.surjLocus_field f y).mpr
        (onto (K := K) (hn y) (hf _ _ hy))
  exact (hn.isBundle.isFinite.surj_iff f x).mpr (fun p => h (hx p))

lemma split (hf : Nowhere f s) (hx : ∀ p, point x p ∈ s)
    (hm : M.HasRank 1) (hn : N.IsBundle) :
    ∃ g, g ∘ₗ f.appL x = LinearMap.id := by
  let P := QC.homObj ⟨M,hm.isBundle⟩ M
  let u : _ ⟶ P := QC.homObjMap ⟨N,hn⟩ ⟨M,hm.isBundle⟩ f (𝟙 M)
  have h : s ⊆ QC.surjLocus u := by
    intro z
    induction z using Pt.inductionField with
    | point K y =>
      intro hy
      obtain ⟨g,hg⟩ := leftInv (K := K) (hm y) (hf _ _ hy)
      refine (QC.surjLocus_field _ _).mpr ?_
      change Surjective (fun t => t ∘ₗ f.appL y)
      exact fun t => ⟨t ∘ₗ g, congrArg (fun s => t ∘ₗ s) hg⟩
  have : P.IsFinite := fun _ y =>
    ((hm.isBundle y).linearMap (hm.isBundle y)).finite
  exact (this.surj_iff u x).mpr (fun p => h (hx p)) (LinearMap.id (M := M.obj x) (R := A))

end

section Algebra
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {V U P S : Submodule R M}

lemma meet (hu : HasRank R (M ⧸ U) i) (hr : HasRank R (Band P S) 1)
    (h : U ≤ S) (hs : Surjective (Band.shift (bot_le (a := P)) h)) :
    HasRank R (M ⧸ (U ⊓ P)) (i+1) := by
  let f : Band (U ⊓ P) U →ₗ[R] Band P S := Band.shift inf_le_right h
  have hi : Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x; obtain ⟨x,rfl⟩ := Band.surj_mk x
    rw [show f = Band.shift .. from rfl, Band.shift_mk, Band.mk_eq,Band.mk_eq]
    exact fun hp => ⟨x.property,hp⟩
  have hf : Surjective f := by
    intro x; obtain ⟨y,rfl⟩ := hs x
    obtain ⟨y,rfl⟩ := Band.surj_mk y
    exact ⟨Band.mk _ _ y,rfl⟩
  rw [Nat.add_comm]
  exact Band.add_rank (hr.equiv (LinearEquiv.ofBijective f ⟨hi,hf⟩).symm) hu inf_le_left


lemma join (hr : HasRank R (Band P ⊤) i) (hv : HasRank R (Band V U) 1)
    (h : V ≤ P)
    (hs : ∃ g, g ∘ₗ Band.shift h (show U ≤ ⊤ from le_top) = LinearMap.id) :
    HasRank R (M ⧸ (U ⊔ P)) (i-1) := by
  let f := Band.shift h (show U ≤ ⊤ from le_top)
  let b : Band P ⊤ →ₗ[R] (M ⧸ (U ⊔ P)) :=
    (Submodule.factor le_sup_right).comp (Band.incl P ⊤)
  have hb : Surjective b := by
    rintro x; obtain ⟨x,rfl⟩ := (U ⊔ P).mkQ_surjective x
    exact ⟨Band.mk _ _ ⟨x,trivial⟩,rfl⟩
  have e : Exact f b := by
    intro x
    constructor
    · obtain ⟨⟨x,_⟩,rfl⟩ := Band.surj_mk x
      intro hx
      obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp
        ((Submodule.Quotient.mk_eq_zero (U ⊔ P) (x := x)).mp hx)
      refine ⟨Band.mk _ _ ⟨y,hy⟩, Eq.symm (sub_eq_zero.mp ?_)⟩
      dsimp only [f]
      rw [Band.shift_mk, ← map_sub,Band.mk_eq]
      change y+z-y ∈ P
      rwa [add_sub_cancel_left]

    · rintro ⟨x,rfl⟩; obtain ⟨x,rfl⟩ := Band.surj_mk x
      have : x.val ∈ U ⊔ P := (show U ≤ U ⊔ P from le_sup_left) x.property
      exact (Submodule.Quotient.mk_eq_zero _).mpr this
  obtain ⟨g,hg⟩ := hs
  let iso := (e.splitInjectiveEquiv hb ⟨g,hg⟩).val
  exact (hr.equiv (iso.trans (.prodComm ..))).of_prod_left hv

end Algebra

variable [Power k q]

lemma distinct (a : X ⟶ Plane k n i) {x : X A} {p}
    (hx : point x p ∉ fixedPts q a) :
    ¬ (a.app x).kernel ≤ ((F q).app (a.app x)).kernel := by
  intro h
  apply hx
  exact ⟨point ⟨x,(plan_eq h).symm⟩ p, ptMap_point ..⟩


lemma plus (x : Plus k q n (i+1) A) (hx : ∀ p, point x p ∉ fixedPts q up) :
    ∃! y, gp.app y = x := by
  have h : Nowhere (Below.shift (.bot up) hasF (.bot _) hasU)
      (fixedPts q (up (k := k) (n := n) (q := q) (i := i+1)))ᶜ :=
    fun y _ hy e => distinct (q := q) (x := y) up hy
      ((Band.shift_zero bot_le (hasU y)).mp e)
  let u := up.app x
  let p := (F q).app u
  let w : Plan n (i+1+1) A := ⟨u.kernel ⊓ p.kernel,
    meet u.hasRank (hasF.line.isLine x) (hasU x)
      (surj h hx hasF.line.isLine)⟩
  refine ⟨⟨(⟨(u,w),inf_le_left,inf_le_right⟩,s.app x),x.property⟩,rfl,?_⟩
  intro y e
  have eu : (gm.app y).val.1 = u := congrArg up.app e
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext eu (plan_eq ?_))) (congrArg s.app e))
  change _ ≤ u.kernel ⊓ ((F q).app u).kernel
  rw [← eu]
  exact le_inf (gm.app y).property.1 (gm.app y).property.2

lemma minus (x : Minus k q n i A) (hx : ∀ p, point x p ∉ fixedPts q um) :
    ∃! y, gm.app y = x := by
  have b := Below.top (um (k := k) (n := n) (q := q) (i := i) ≫ F q)
  have h : Nowhere (Below.shift inU b inF (.top _)) (fixedPts q um)ᶜ :=
    fun y _ hy e => distinct (q := q) (x := y) um hy
      ((Band.shift_zero (inF y) le_top).mp e)

  let u := um.app x
  let p := (F q).app u
  let w : Plan n (i-1) A := ⟨u.kernel ⊔ p.kernel,
    join (b.rank x) (inU.line.isLine x) (inF x)
      (split h hx inU.line.isLine b.rank.isBundle)⟩
  refine ⟨⟨(x,w),le_sup_left,le_sup_right⟩,rfl,?_⟩
  intro y e
  refine Subtype.ext (Prod.ext e (Eq.symm (plan_eq ?_)))
  have eu : gu.app y = u := congrArg um.app e
  change u.kernel ⊔ ((F q).app u).kernel ≤ _
  rw [← eu]
  exact sup_le y.property.1 y.property.2

variable [AmpleAPI] [Grass.API] [IsAlgClosed k]

lemma minusOff (h : i+1 < n) :
    Change.Off q (gm (k := k) (n := n) (q := q) (i := i+1)) um :=
  ⟨Sheets.dense_minus h,minus⟩

lemma plusOff (h : i+1 < n) :
    Change.Off q (gp (k := k) (n := n) (q := q) (i := i+1)) up :=
  ⟨Sheets.dense_plus h,plus⟩

end Away
end OAI.NumberTheory.Langlands.LatticeModifications.Two
