module

public import OAI.NumberTheory.Transcendence.Geo.Affine.WLBoundary
public import OAI.NumberTheory.Transcendence.Geo.Betti.Excision
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec

import OAI.NumberTheory.Transcendence.Geo.Affine.Excision
import OAI.NumberTheory.Transcendence.Geo.An.Set
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Transcendence.Geo.Betti.RelVanishing
import OAI.NumberTheory.Transcendence.Geo.PD.SNC
import OAI.NumberTheory.Transcendence.Geo.PD.PairPull
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import OAI.NumberTheory.Transcendence.Geo.Point.SupportInf
import Mathlib.Algebra.CharZero.Infinite
import OAI.NumberTheory.Transcendence.Geo.Resolution.Dimension
import OAI.NumberTheory.Transcendence.Geo.Proj.Pointed
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Ideal.Dense

/-!
# Union form of Weak Lefschetz

Suppose `X` is smooth proper of pure dimension with three sets of SNC divisors:
a *slice* (one label, with affine complement),
some *infinity* divisors and some *boundary* divisors.
On the complement of infinity we have vanishing of relative
cohomology against the slice union boundary in degrees less than
the dimension (`boundary_gap`).

This follows from `WeakLefschetz.Boundary` by induction on the
boundary divisors, using closed Mayer–Vietoris.

Auxiliary results about relative vanishing ("gap"), especially
behavior under proper excision, used also in the singular case.

As an application, the slicing lemma `open_gap` for possibly
singular quasi-projectives. This uses two resolution inputs: one
to resolve outside a smooth open, one to compactify extending
the resulting boundary. The slice upstairs is chosen after this
second step, so applies on each boundary intersection. The new
complement downstairs is obtained by removing the image of the
slice inside the original open.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open Set Scheme.IdealSheafData

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton

open Betti SFT

variable {K : Type} [Field K]

variable {X Y Z : SchFT K} {n : ℤ}

/-- The given map (typically a closed immersion) has vanishing relative
Betti cohomology in a given degree, all embeddings. -/
def Gap (f : Y ⟶ X) (n : ℤ) : Prop :=
  ∀ s : K →+* ℂ, Subsingleton (relCohom ℚ (f.an (Sp.pt s)) n)

namespace Gap
variable {f : Y ⟶ X} {g : Z ⟶ Y}

lemma iff :
    Gap f n ↔ ∀ s : K →+* ℂ,
      Function.Surjective (pullH ℚ (f.an (Sp.pt s)) (n-1)) ∧
      Function.Injective (pullH ℚ (f.an (Sp.pt s)) n) :=
  forall_congr' fun _ => relCohom_zero_iff (sub_add_cancel n 1)

lemma id (X : SchFT K) (n : ℤ) : Gap (𝟙 X) n := by
  simp [iff, Function.injective_id, Function.surjective_id]

lemma comp (hg : Gap g n) (hf : Gap f n) : Gap (g ≫ f) n := by
  rw [iff] at *
  intro s
  rw [comp_an, pullH_comp, pullH_comp]
  exact ⟨(hg s).1.comp (hf s).1, (hg s).2.comp (hf s).2⟩

lemma peel (h : Gap (g ≫ f) n) (hg : Gap g (n-1)) : Gap f n := by
  rw [iff] at *
  intro s
  specialize h s
  rw [comp_an, pullH_comp, pullH_comp] at h
  refine ⟨fun y => ?_, fun _ _ e => h.2 (congrArg (pullH ℚ (g.an (Sp.pt s)) n) e)⟩
  obtain ⟨x,hx⟩ := h.1 (pullH ℚ (g.an (Sp.pt s)) _ y)
  exact ⟨x, (hg s).2 hx⟩

lemma transfer {f' : Z ⟶ X} [IsClosedImmersion f.hom] [IsClosedImmersion f'.hom]
    (h : Gap f n) (e : range f.hom = range f'.hom) : Gap f' n := by
  rw [iff] at *
  intro s
  let s' := Sp.pt s
  have ee : range (f'.an s') = range (f.an s') := by rw [Hom.range_an, Hom.range_an, e]
  let a := (f.isClosedEmbedding_an s').isEmbedding.toHomeomorph
  let b := (f'.isClosedEmbedding_an s').isEmbedding.toHomeomorph
  let u := b.trans ((Homeomorph.setCongr ee).trans a.symm)
  let v : C(Z.pt s', Y.pt s') := ⟨u, u.continuous⟩
  have fac : f'.an s' = (f.an s').comp v := by
    ext1 z
    exact congrArg Subtype.val (a.apply_symm_apply ((Homeomorph.setCongr ee) (b z))).symm
  rw [fac, pullH_comp, pullH_comp]
  have hv := pullH_bijective ℚ v u.isHomeomorph
  exact ⟨(hv _).2.comp (h s).1, (hv _).1.comp (h s).2⟩

variable [BettiExcision]

lemma of_excision {i : Z ⟶ X} {W : SchFT K} {a : W ⟶ Z} {b : W ⟶ Y}
    (ex : IsProperExcision i.hom f.hom)
    (sq : IsPullback a.hom b.hom i.hom f.hom)
    (h : Gap b n) : Gap i n := by
  intro s
  have := h s
  exact (BettiExcision.excision (Sp.pt s) ℚ i f a b (.inl ex) sq).qiso n |>.1.subsingleton

lemma of_excision_comap {I : X.X.IdealSheafData}
    (ex : IsProperExcision (X.closedImm I).hom f.hom)
    (h : Gap (Y.closedImm (I.comap f.hom)) n) : Gap (X.closedImm I) n :=
  of_excision ex (a := f.closedSub _ I le_rfl) (f.isPullback_closedSub I) h

end Gap

lemma range_closedImm (X : SchFT K) (I : X.X.IdealSheafData) :
    range (X.closedImm I).hom = (I.support : Set X.X) := by
  rw [closedImm_hom, range_subschemeι]

lemma Gap.union [BettiExcision] {I J : X.X.IdealSheafData}
    (h : Gap (X.closedImm I) n)
    (h' : Gap ((X.closedSub J).closedImm (I.comap (X.closedImm J).hom)) (n-1)) :
    Gap (X.closedImm (I ⊓ J)) n := by
  let a := X.closedIncl (inf_le_left (a := I) (b := J))
  let b := X.closedIncl (inf_le_right (a := I) (b := J))
  let c := X.closedImm (I ⊓ J)
  have : IsClosedImmersion a.hom := by unfold a; rw [closedIncl_hom]; infer_instance
  have : IsClosedImmersion b.hom := by unfold b; rw [closedIncl_hom]; infer_instance
  have ca : a.hom ≫ c.hom = (X.closedImm I).hom := by rw [← comp_hom, closedIncl_imm]
  have cb : b.hom ≫ c.hom = (X.closedImm J).hom := by rw [← comp_hom, closedIncl_imm]
  have ex : IsProperExcision a.hom b.hom := by
    apply IsProperExcision.of_closed_cover
    intro z
    have hz : c.hom z ∈ range (a.hom ≫ c.hom) ∨ c.hom z ∈ range (b.hom ≫ c.hom) := by
      rw [ca, cb, range_closedImm, range_closedImm]
      have : c.hom z ∈ range c.hom := mem_range_self _
      rw [range_closedImm, support_inf] at this
      exact this
    exact hz.imp (fun ⟨x,hx⟩ => ⟨x,c.hom.isClosedEmbedding.injective hx⟩)
      (fun ⟨x,hx⟩ => ⟨x,c.hom.isClosedEmbedding.injective hx⟩)
  refine Gap.peel (g := a) (by unfold a; rwa [closedIncl_imm])
    (Gap.of_excision (a := (X.closedImm J).closedSub _ I le_rfl) ex ?_ h')
  have sq := (X.closedImm J).isPullback_closedSub I
  -- Rewrite just base arrows of square.
  have sq' : IsPullback ((X.closedImm J).closedSub _ I le_rfl).hom
      ((X.closedSub J).closedImm (I.comap (X.closedImm J).hom)).hom
      (a.hom ≫ c.hom) (b.hom ≫ c.hom) := by rwa [ca, cb]
  refine .mk' (by rw [← cancel_mono c.hom, Category.assoc, Category.assoc]; exact sq'.w)
    (fun _ _ _ => sq'.hom_ext) ?_
  intro _ u v huv
  exact ⟨sq'.lift u v (by rw [← Category.assoc, huv, Category.assoc]),
    sq'.lift_fst .., sq'.lift_snd ..⟩

/-- Relative WL in the presence of infinity labels (complement
of `L`) and boundary labels (in `L`, other than the slice). The
pattern of induction follows the project's
`WeakLefschetz.Boundary.assemblyStep`. -/
theorem boundary_gap [BettiExcision] (wl : WeakLefschetz.Boundary)
    {X U : SchFT K} [IsProper X.π]
    {ι : Type} {D : ι → X.X.IdealSheafData}
    (h : X.π.SNC D) (i : ι) (ha : IsAffineOpen (D i).support.compl)
    (L : ι → Prop) (hi : L i)
    (d : ℕ) (hd : ∀ x, X.π.rdim x = d)
    (u : U ⟶ X) [op : IsOpenImmersion u.hom]
    (hu : ∀ x, x ∈ range u.hom ↔ ∀ j, ¬L j → x ∉ (D j).support) :
    ∃ I : U.X.IdealSheafData,
      (∀ x, x ∈ I.support ↔ ∃ j, L j ∧ u.hom x ∈ (D j).support) ∧
        ∀ n < (d : ℤ), Gap (U.closedImm I) n := by
  induction ι using (measure Nat.card).wf.induction generalizing X U d with
  | _ ι ih =>
    by_cases honly : ∀ j, L j → j = i
    · have e : ∀ j, L j ↔ j = i := fun j => ⟨honly j, fun eq => eq.symm ▸ hi⟩
      refine ⟨(D i).comap u.hom, ?_, fun n hn s => wl s h i ha d hd u ?_ n hn⟩
      · simp only [support_comap, e, exists_eq_left]
        exact fun _ => .rfl
      · simpa only [e] using hu
    push Not at honly
    obtain ⟨j,hj,hne⟩ := honly
    have := h.finite
    let κ := {k : ι // k ≠ j}
    let l : κ := ⟨i,hne.symm⟩
    let L' (k : κ) := L k.val
    have lt : Nat.card κ < Nat.card ι := by
      classical
      let := Fintype.ofFinite ι
      let := Fintype.ofFinite κ
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_injective_of_notMem _ Subtype.val_injective
        (b := j) (fun ⟨k,hk⟩ => k.2 hk)
    have hu' (x) : x ∈ range u.hom ↔ ∀ k : κ, ¬L' k → x ∉ (D k).support := by
      rw [hu]
      exact ⟨fun a k => a k, fun a k hk => a ⟨k,fun e => hk (e.symm ▸ hj)⟩ hk⟩
    obtain ⟨I,hI,vi⟩ :=
      ih κ lt (h.restrict Subtype.val_injective) l ha L' hi d hd u hu'
    let J := (D j).comap u.hom
    refine ⟨I ⊓ J, ?_, fun n hn => (vi n hn).union ?_⟩
    · intro x
      unfold J
      rw [support_inf, support_comap]
      change x ∈ I.support ∨ u.hom x ∈ (D j).support ↔ _
      rw [hI]
      refine ⟨fun h => h.elim (fun ⟨k,hk⟩ => ⟨k,hk⟩) (fun h => ⟨j,hj,h⟩),
        fun ⟨k,hk,hx⟩ => ?_⟩
      by_cases e : k = j
      · exact Or.inr (e ▸ hx)
      · exact Or.inl ⟨⟨k,e⟩,hk,hx⟩
    -- On the j-face, the same slice works.
    let b := X.closedImm (D j)
    let c := u.closedSub _ (D j) le_rfl
    have sq := u.isPullback_closedSub (D j)
    have : IsProper (X.closedSub (D j)).π := by rw [← b.over]; infer_instance
    have : IsOpenImmersion c.hom := MorphismProperty.of_isPullback sq.flip op
    have ha' : IsAffineOpen ((D i).comap b.hom).support.compl := by
      rw [support_comap]
      exact ha.preimage _
    obtain ⟨T,hT,vt⟩ := ih κ lt (snc_closedSub h j) l ha' L' hi (d-1)
      (pureDim_closedSub h j hd) c (fun x => by
        rw [range_cart_sq sq]
        simp only [support_comap]
        exact hu' _)
    refine (vt _ (by omega)).transfer ?_
    rw [range_closedImm, range_closedImm, support_comap]
    ext x
    change x ∈ T.support ↔ (U.closedImm J).hom x ∈ I.support
    rw [hT, hI]
    simp only [support_comap]
    have e : u.hom ((U.closedImm J).hom x) = b.hom (c.hom x) :=
      congrArg (fun f => f x) sq.w.symm
    rw [e]
    rfl

variable [CharZero K] [BettiExcision] [Resolution]

/-- For SNC on a smooth quasi-projective scheme with nonempty complement,
obtain a larger closed support, still with nonempty complement, with
relative cohomology zero below the dimension.

Uses SNC compactification and Bertini, similarly to the project's
`Geo.Affine.WLSliceProof`. -/
theorem snc_gap (wl : WeakLefschetz.Boundary)
    [IsQuasiProjective X.π] {ι : Type} {D : ι → X.X.IdealSheafData}
    (h : X.π.SNC D) (d : ℕ) (hd : ∀ x, X.π.rdim x = d)
    (V : Set X.X) (ho : IsOpen V) (hne : V.Nonempty)
    (hv : ∀ x, x ∈ V ↔ ∀ i, x ∉ (D i).support) :
    ∃ I : X.X.IdealSheafData,
      Vᶜ ⊆ I.support ∧ (∃ x, x ∉ I.support) ∧
        ∀ n < (d : ℤ), Gap (X.closedImm I) n := by
  obtain ⟨M,p,E,cE,sE⟩ := Resolution.compactifyExt X.π D h
  have := IsProjective.isProper M.π
  have : IsSFT M.π := {}
  let Y : SchFT K := ⟨_,M.π⟩
  let u : X ⟶ Y := ⟨M.j,M.over⟩
  obtain ⟨H,sH,_,aff⟩ := sE.bertini_pointed finite_empty (by simp) (by simp)
  let L : Option (ι ⊕ Fin M.n) → Prop :=
    fun i => i.elim True (Sum.elim (fun _ => True) (fun _ => False))
  have : IsProper Y.π := ‹IsProper M.π›
  have : IsOpenImmersion u.hom := M.openImm
  obtain ⟨I,hI,gap⟩ := boundary_gap (X := Y) wl sH none aff L trivial d (M.rdim_eq hd) u
    (fun x => by
      simpa [L, Option.forall, Sum.forall] using M.range x)
  have v (x) : x ∈ V ↔ ∀ i, M.j x ∉ (E i).support := by
    simp only [hv, ← cE, support_comap]
    rfl
  have hh (x) : x ∈ I.support ↔ M.j x ∈ H.support ∨ x ∉ V := by
    simp [hI, v, L, Option.exists, Sum.exists]
    rfl
  refine ⟨I,fun x hx => (hh x).mpr (Or.inr hx), ?_, gap⟩
  have dense : Dense (((H.comap M.j).support : Set X.X)ᶜ) :=
    ((u.snc_comap sH).isCartier none).dense_compl
  rw [support_comap] at dense
  obtain ⟨x,hx,hx'⟩ := dense.inter_open_nonempty V ho hne
  exact ⟨x, fun e => ((hh x).mp e).elim hx' (fun h => h hx)⟩

/-- The basic slicing step on a (possibly singular) quasi-projective.
Shrink any nonempty smooth open of pure dimension `d` to a nonempty open
with vanishing against its complement below degree `d`. -/
theorem open_gap (wl : WeakLefschetz.Boundary) [IsQuasiProjective X.π]
    {U : Scheme.{0}} [Nonempty U]
    (u : U ⟶ X.X) [IsOpenImmersion u] (sm : Smooth (u ≫ X.π))
    (d : ℕ) (hd : ∀ x, (u ≫ X.π).rdim x = d) :
    ∃ I : X.X.IdealSheafData,
      (range u)ᶜ ⊆ I.support ∧ (∃ x, x ∉ I.support) ∧
        ∀ n < (d : ℤ), Gap (X.closedImm I) n := by
  obtain ⟨M,p,r⟩ := Resolution.resolve u X.π sm
  have := r.projective
  have := IsProjective.isProper p
  have : IsSFT M.π := by rw [← r.over]; constructor
  let Y : SchFT K := ⟨_,M.π⟩
  let f : Y ⟶ X := ⟨p,r.over⟩
  have : IsQuasiProjective Y.π := M.quasiProjective
  obtain ⟨J,hJ,hne,gap⟩ := snc_gap (X := Y) wl M.snc d (M.rdim_eq hd) (range M.j)
    M.j.isOpenEmbedding.isOpen_range (range_nonempty _) M.range
  let A := M.j ⁻¹' (J.support : Set M.Y)ᶜ
  let W := u '' A
  have hW : IsOpen W := u.isOpenEmbedding.isOpenMap _
    (J.support.isClosed.isOpen_compl.preimage M.j.continuous)
  have sub : W ⊆ range u := image_subset_range _ _
  have e (x) : p (M.j x) = u x := congrArg (fun f => f x) r.comm
  have key (y) : p y ∈ W ↔ y ∉ J.support := by
    constructor
    · intro h
      obtain ⟨x,rfl⟩ : y ∈ range M.j := r.preimage ▸ show y ∈ p ⁻¹' range u from sub h
      rw [e] at h
      exact (u.isOpenEmbedding.injective.mem_set_image).mp h
    · intro h
      obtain ⟨x,rfl⟩ : y ∈ range M.j := not_not.mp fun z => h (hJ z)
      exact ⟨x,h,(e x).symm⟩
  let I := vanishingIdeal ⟨_,hW.isClosed_compl⟩
  have eq : (I.support : Set X.X) = Wᶜ := coe_support_vanishingIdeal _
  have ex : IsProperExcision (X.closedImm I).hom p := by
    refine ⟨inferInstance, inferInstance, ?_⟩
    intro L _ x hx
    rw [Scheme.Hom.range_pt_support, range_closedImm, eq] at hx
    have hx' : x.support ∈ range u := sub (not_not.mp hx)
    obtain ⟨a,ha⟩ : x ∈ range u.pt := by rw [u.range_pt_support]; exact hx'
    have ep (b : U.pt L) : p.pt (M.j.pt b) = u.pt b := by rw [← Scheme.pt.pt_comp, r.comm]
    refine ⟨M.j.pt a,(ep a).trans ha,fun y hy => ?_⟩
    obtain ⟨b,rfl⟩ : y ∈ range M.j.pt := by
      rw [M.j.range_pt_support, ← r.preimage]
      rw [← hy] at hx'
      exact hx'
    exact congrArg _ (u.pt_injective (((ep b).symm.trans hy).trans ha.symm))
  refine ⟨I, by rw [eq]; exact compl_subset_compl.mpr sub, ?_, fun n hn => ?_⟩
  · obtain ⟨y,hy⟩ := hne
    exact ⟨p y, fun h => (eq.subset h) ((key y).mpr hy)⟩
  refine Gap.of_excision_comap (f := f) ex ((gap n hn).transfer ?_)
  rw [range_closedImm, range_closedImm, support_comap]
  ext y
  change y ∈ J.support ↔ p y ∈ (I.support : Set X.X)
  rw [eq, mem_compl_iff, key, not_not]

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Skeleton
