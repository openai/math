module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegrePlane
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreRules
public import OAI.NumberTheory.Transcendence.Geo.Proj.RelHyperplane
import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine

/-!
# The local cutting lemma; arranging to work on charts via open covers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open Filter CategoryTheory TopologicalSpace AlgebraicGeometry
open PSpace
open Classical
open scoped Matrix

variable {K ι κ : Type}

/-! ## Splitting an affine chart into a tube -/

section

variable [Finite ι] {S : Scheme.{0}}

abbrev Wall (S : Scheme.{0}) (k : ι) := SFT.affSpace {j // j ≠ k} S

open SFT

/-- Distinguish one affine coordinate. -/
def splitAff (S : Scheme.{0}) (k : ι) : affSpace ι S ≅ Tube (Wall S k) where
  hom := pair (affReindex Subtype.val _) (affReindex (fun _ => k) _)
  inv := toAffSpace _ fun j =>
    if h : j ≠ k then (fst _ _).affCoord ⟨j, h⟩
    else (snd _ _).affCoord ()
  inv_hom_id := by
    apply prod_ext <;>
      simp only [Category.assoc, pair_fst, pair_snd, Category.id_comp] <;>
      apply affSpace_ext
    · intro j; rw [affCoord_comp_reindex, affCoord_toAffSpace, dite_eq_left j.property]
    · rintro ⟨⟩; rw [affCoord_comp_reindex, affCoord_toAffSpace, dite_eq_right (not_not_intro rfl)]
  hom_inv_id := by
    apply affSpace_ext
    intro j
    rw [affCoord_comp, affCoord_toAffSpace]
    by_cases h : j ≠ k
    · rw [dite_eq_left h, ← affCoord_comp, pair_fst, affCoord_reindex]; rfl
    · rw [dite_eq_right h, ← affCoord_comp, pair_snd, affCoord_reindex]
      obtain rfl := not_not.mp h; rfl

variable {R : Type} [Field R] {s : S.pt R}

def coord (x : (affSpace ι S).pt s) (i : ι) : R :=
  x.val.evalTop (AffineSpace.coord S i)

lemma coord_pt {X : SFT S} (f : X ⟶ affSpace ι S) (x : X.pt s) (i : ι) :
    coord (f.pt x) i = x.val.evalTop (f.affCoord i) := rfl

lemma coord_split (k : ι) (x : (Tube (Wall S k)).pt s) (j : ι) :
    coord ((splitAff S k).inv.pt x) j =
      if h : j ≠ k then coord ((fst _ _).pt x) ⟨j, h⟩
      else coord ((snd _ _).pt x) () := by
  rw [coord_pt, splitAff]
  simp only [affCoord_toAffSpace]
  split <;> rfl

lemma coord_ext (x y : (affSpace ι S).pt s) (h : ∀ i, coord x i = coord y i) :
    x = y := by
  apply Subtype.ext
  apply Scheme.pt.ext
  apply AffineSpace.hom_ext
  · exact congrArg Scheme.pt.hom (x.property.trans y.property.symm)
  · intro i
    apply Sp.global.symm.injective
    exact h i

lemma coord_origin (x : (base S).pt s) :
    coord ((origin S).pt x) () = 0 := by
  rw [coord_pt, origin, affCoord_toAffSpace]
  exact map_zero x.val.evalTop

lemma mem_zcut (Y : SFT S) (x : (Tube Y).pt s) :
    x.val.support ∈ zcut Y ↔ coord ((snd _ _).pt x) () = 0 := by
  have := isClosedImmersion_point (origin S)
  rw [zcut, sliceClosed_eq]
  change ((snd _ _).pt x).val.support ∈ Set.range (origin S).hom ↔ _
  rw [inm_range]
  constructor
  · rintro ⟨p, e⟩; rw [← e, coord_origin]
  · intro h
    exact ⟨basePt s, coord_ext _ _ (fun | () => (coord_origin _).trans h.symm)⟩

abbrev Hole (i : ι) := {j // j ≠ i}

variable (i : ι)

lemma chart_in (x : (affSpace (Hole i) S).pt s) :
    InChart (relPt ((relChartIncl S i).pt x)) i := by
  rw [inChart_iff]
  change (relChartIncl S i).hom x.val.support ∈ (relChartOpen S i : Set _)
  rw [← range_relChartIncl]
  exact ⟨_, rfl⟩

lemma norm_relChart (x : (affSpace (Hole i) S).pt s) (j : Hole i) :
    normVec i (relPt ((relChartIncl S i).pt x)) j = coord x j := by
  rw [(chart_in i x).normVec_def]
  have h : ⊤ ≤ ((x.val.hom ≫ ofAffine S i) ≫ Limits.prod.snd) ⁻¹ᵁ chart i :=
    chart_in i x
  change Sp.global.symm ((((x.val.hom ≫ ofAffine S i) ≫ Limits.prod.snd).appLE _ _ h)
    (ratio i j)) = _
  rw [Scheme.Hom.comp_appLE, ConcreteCategory.comp_apply]
  rw [← Scheme.Hom.appLE_comp_appLE _ _ _ _ _ (preimage_ofAffine S i).ge (by exact le_rfl),
    Scheme.Hom.appLE_top, ConcreteCategory.comp_apply]
  rw [coord, ← ofAffine_ratio S i j]
  rfl

def tubeMap (S : Scheme.{0}) (i : ι) (k : Hole i) :
    Tube (Wall S k) ⟶ rel ι S :=
  (splitAff S k).inv ≫ relChartIncl S i

variable (k : Hole i)

instance : IsOpenImmersion (tubeMap S i k).hom := by
  rw [tubeMap, comp_hom]
  infer_instance

lemma range_tube : Set.range (tubeMap S i k).hom = (relChartOpen S i : Set _) := by
  rw [tubeMap, comp_hom, ← range_relChartIncl]
  change Set.range ((relChartIncl S i).hom ∘ (splitAff S k).inv.hom) = _
  rw [Set.range_comp, (splitAff S k).inv.hom.surjective.range_eq, Set.image_univ]

def tubeVec (x : (Tube (Wall S k)).pt s) : ι → R :=
  normVec i (relPt ((tubeMap S i k).pt x))

lemma tubeRep (x : (Tube (Wall S k)).pt s) :
    Rep (relPt ((tubeMap S i k).pt x)) (tubeVec i k x) := by
  rw [tubeVec, tubeMap, pt_comp]
  exact (chart_in ..).rep

lemma tube_zero (x : (Tube (Wall S k)).pt s) :
    tubeVec i k x k = 0 ↔ x.val.support ∈ zcut (Wall S k) := by
  rw [tubeVec, tubeMap, pt_comp, norm_relChart, coord_split, dite_eq_right (not_not_intro rfl),
    mem_zcut]

lemma tube_vertical (x : (Tube (Wall S k)).pt s) (a : ι) (h : a ≠ k.val) :
    tubeVec i k ((zslice _).pt ((foot _).pt x)) a = tubeVec i k x a := by
  simp only [tubeVec, tubeMap, pt_comp]
  by_cases g : a = i
  · subst a
    rw [(chart_in ..).normVec_self, (chart_in ..).normVec_self]
  have hk : (⟨a, g⟩ : Hole i) ≠ k := fun e => h (congrArg Subtype.val e)
  rw [norm_relChart i _ ⟨a, g⟩, norm_relChart i _ ⟨a, g⟩, coord_split, coord_split,
    dite_eq_left hk, dite_eq_left hk, zslice, ← pt_comp, boxSlice_fst, pt_id]

end

namespace Shrink

variable [Field K] (P : Shrink K) [Fintype ι]

lemma van_compl (i : P.I) (a : ι) :
    (P.flat i (van K a)).compl = relChartOpen (P.S i) a := by
  let e : Hole a ↪ ι := .subtype _
  have ha : a ∉ Set.range e := by rintro ⟨j, h⟩; exact j.property h
  have w : ran (embMat K e) = van K a := by
    ext x
    rw [mem_van]
    constructor
    · rintro ⟨y, rfl⟩
      exact embMat_mulVec_out _ _ ha
    · intro h
      refine ⟨x ∘ e, funext fun j => ?_⟩
      change (embMat K e *ᵥ _) j = _
      by_cases eq : j = a
      · rw [eq, h, embMat_mulVec_out _ _ ha]
      exact embMat_mulVec_at e _ ⟨j, eq⟩
  have r := P.flat_ran i _ (embMat_inj e)
  rw [map_embMat, w, ← relEmb_eq] at r
  refine SetLike.coe_injective ?_
  rw [← range_relChartIncl, rel_hyperplane]
  exact congrArg (·ᶜ) r

lemma tube_van (i : P.I) (a : ι) (k : Hole a) :
    (tubeMap (P.S i) a k).hom ⁻¹' P.flat i (van K k.val) =
      zcut (Wall (P.S i) k) := by
  apply Set.ext
  apply by_field
  intro R _ s x
  refine Iff.trans ?_ (tube_zero a k x)
  apply not_iff_not.mp
  change (tubeMap (P.S i) a k).hom _ ∈ (P.flat i (van K k.val)).compl ↔ _
  rw [P.van_compl]
  have h := tubeRep a k x
  rw [← ne_eq, ← isUnit_iff_ne_zero, ← h.inChart_iff, inChart_iff]
  rfl

lemma tube_flat [DecidableEq ι] (a : ι) (k : Hole a)
    (H : Plane K ι) (h : Pi.single k.val 1 ∈ H) :
    ∀ᶠ i in P.l, ∀ x,
      (tubeMap (P.S i) a k).hom ((zslice _).hom ((foot _).hom x)) ∈ P.flat i H ↔
      (tubeMap (P.S i) a k).hom x ∈ P.flat i H := by
  obtain ⟨T, rfl⟩ := exists_eqs H
  rw [mem_vanish, Matrix.mulVec_single_one] at h
  filter_upwards [P.lift T, P.eqns T]
  rintro i ⟨t, rfl⟩ e
  apply by_field
  intro R _ s x
  let y := (zslice _).pt ((foot _).pt x)
  refine (e t rfl (tubeRep a k y)).trans (Iff.trans ?_ (e t rfl (tubeRep a k x)).symm)
  suffices t.map s.evalTop *ᵥ tubeVec a k y = t.map s.evalTop *ᵥ tubeVec a k x by
    rw [mem_vanish, mem_vanish, this]
  funext r
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = k.val
  · subst j
    have hz : t r k.val = 0 := P.inj i (by rw [map_zero]; exact congrFun h r)
    simp only [Matrix.map_apply, hz, map_zero, zero_mul]
  · rw [show tubeVec a k y j = _ from tube_vertical a k x j hj]

variable {V D L H : Plane K ι}

lemma affine (hl : Hyper L) (hn : ¬ V ≤ L) :
    ∀ᶠ i in P.l, ∃ (μ : Type) (_ : Finite μ), Nonempty (SFT.affSpace μ (P.S i) ≅
      (patch (rel ι (P.S i)) (P.flat i L).compl (P.flat i V)).sub) := by
  obtain ⟨n, A, inj, rfl, k⟩ := basis_chart hl hn
  filter_upwards [P.lift_split A inj, P.preimage A L]
  rintro i ⟨a, rfl, h⟩ p
  specialize p a rfl h
  rw [k] at p
  let j : Option (Fin n) := none
  have := isClosedImmersion_relMat a h
  let f := relChartIncl (P.S i) j ≫ relMat a h
  have : IsImmersion f.hom := by unfold f; rw [SFT.comp_hom]; infer_instance
  have := Smooth.isReduced (SFT.affSpace (Hole j) (P.S i)).π
  refine ⟨Hole j, inferInstance, ⟨SFT.Locus.identify _ f ?_⟩⟩
  change Set.range ((relMat a h).hom ∘ (relChartIncl _ j).hom) =
    (P.flat i (ran (a.map (P.gen i))) : Set _) ∩ (P.flat i L : Set _)ᶜ
  rw [Set.range_comp, P.flat_ran i a h, range_relChartIncl, ← P.van_compl]
  have e : (relMat a h).hom ⁻¹' (P.flat i L : Set _)ᶜ =
      (P.flat i (van K j)).compl :=
    Set.ext fun x => not_congr (p x)
  rw [← e, Set.image_preimage_eq_inter_range, Set.inter_comm]

lemma aligned (hd : Hyper D) (hl : Hyper L)
    (p : ¬ V ⊓ H ≤ D) (q : ¬ V ⊓ D ≤ L) :
    ∀ᶠ i in P.l, Aligned (P.flat i V) (P.flat i D) (P.flat i H) (P.flat i L).compl := by
  obtain ⟨n, A, inj, rfl, e, l, axis⟩ := basis_aligned hd hl _ p q
  let j : Option (Option (Fin n)) := some none
  let k : Hole j := ⟨none, by simp [j]⟩
  filter_upwards [P.lift_split A inj, P.preimage A D, P.preimage A L, P.preimage A H,
    P.tube_flat j k _ axis, P.meet (van K k.val) (van K j)]
  rintro i ⟨a, rfl, h⟩ d m b v s
  specialize d a rfl h
  rw [e] at d
  have := isClosedImmersion_relMat a h
  have r := P.flat_ran i a h
  obtain ⟨U, op, u⟩ := (relMat a h).hom.isEmbedding.isInducing.isOpen_iff.mp
    (relChartOpen (P.S i) j).isOpen
  refine ⟨_, tubeMap (P.S i) j k ≫ relMat a h, ⟨U, op⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SFT.comp_hom]; infer_instance
  · change Set.range ((relMat a h).hom ∘ (tubeMap _ j k).hom) = _ ∩ U
    rw [r, Set.range_comp, range_tube, ← u, Set.image_preimage_eq_inter_range, Set.inter_comm]
  · intro y hy hL hD
    obtain ⟨x, rfl⟩ := r.subset hy
    apply u.symm.subset
    rw [← P.van_compl]
    intro hx
    apply hL
    refine (m a rfl h x).mpr (P.mono i
      (show van K k.val ⊓ van K j ≤ _ from l) ?_)
    rw [s]
    exact ⟨(d x).mp hD, hx⟩
  · rw [← P.tube_van i j k]
    exact Set.ext fun x => d _
  · intro x
    exact (b a rfl h _).trans ((v x).trans (b a rfl h _).symm)

/-! ## Local cutting -/

variable {s c : Pack K ι}

/-- The open after deletions. -/
def exterior (i : P.I) (s : Pack K ι) : (rel ι (P.S i)).X.Opens :=
  (P.total i s).compl

lemma exterior_insert (i : P.I) (V : Plane K ι) (s : Pack K ι) :
    P.exterior i (insert V s) = P.exterior i s ⊓ (P.flat i V).compl := by
  rw [exterior, total_insert, inf_comm]
  apply SetLike.ext
  exact fun _ => not_or

lemma outside (i : P.I) (h : V ∈ s) : P.exterior i s ≤ (P.flat i V).compl :=
  fun _ hx hv => hx (P.summand i h hv)

lemma patch_mono (i : P.I) (U : (rel ι (P.S i)).X.Opens)
    {A B : Closeds (rel ι (P.S i)).X} (h : A ≤ B) :
    patch _ U A ≤ patch _ U B :=
  fun _ hx => ⟨h hx.1, hx.2⟩

lemma piece_empty (i : P.I) (h : D ∈ s) (le : V ≤ D) (d : ℤ)
    (A : Closeds (rel ι (P.S i)).X) :
    Piece _ d (P.exterior i s) (P.flat i V) A :=
  Piece.of_cover fun _ hx k => (P.outside i h k (P.mono i le hx)).elim

lemma first_del (hl : Hyper L) (hh : Hyper H) (g : General H V {L}) :
    ∀ᶠ i in P.l, Piece _ (pdim V) (P.exterior i {L}) (P.flat i V) (P.flat i H) := by
  by_cases h : V ≤ L
  · exact Eventually.of_forall fun i => P.piece_empty i (by simp) h _ _
  simp_rw [exterior, total_singleton, Piece]
  by_cases z : V ⊓ L = ⊥
  · have n : ¬ V ≤ H := fun e => h (by rw [g.avoids e]; exact bot_le)
    have d : pdim V = 0 := by
      have := hl.cut h
      rw [z, pdim_bot] at this
      omega
    have b : V ⊓ H = ⊥ := bot_of_pdim (by rw [hh.cut n, d]; decide)
    filter_upwards [P.meet V H, P.affine hl h]
    rintro i m ⟨μ, _, f⟩
    rw [d, ← m, b, flat_bot, patch, patch, SFT.Locus.closed_bot, bot_inf_eq]
    exact PurePair.aff_bot f.some
  have n := hh.switch hl h (mt (g.inf (D := L) (by simp)).avoids z)
  filter_upwards [P.meet V H, P.affine hl h, P.affine hl n]
  rintro i m ⟨_, _, f⟩ ⟨_, _, k⟩
  rw [← m]
  exact PurePair.aff _ (P.patch_mono i _ (P.mono i inf_le_left)) f.some k.some

lemma redundant (m : L ∈ s) (h : V ⊓ D ≤ L) :
    ∀ᶠ i in P.l, ∀ d H, Piece _ d (P.exterior i s) (P.flat i V) H →
      Piece _ d (P.exterior i (insert D s)) (P.flat i V) H := by
  filter_upwards [P.meet V D] with i e d H p
  have le : P.flat i V ⊓ P.flat i D ≤ P.flat i L := by rw [← e]; exact P.mono i h
  have q : patch _ (P.exterior i (insert D s)) (P.flat i V) =
      patch _ (P.exterior i s) (P.flat i V) := by
    rw [exterior_insert, ← patch_opens]
    exact inf_eq_left.mpr (fun _ hx k => P.outside i m hx.2 (le ⟨hx.1, k⟩))
  rw [Piece, ← patch_inter, q]
  exact p.boundary

lemma delete_all (ne : s.Nonempty) (hs : Hypers s)
    (hh : Hyper H) (g : General H V s) :
    ∀ᶠ i in P.l, Piece _ (pdim V) (P.exterior i s) (P.flat i V) (P.flat i H) := by
  induction s using Finset.induction_on generalizing V with
  | empty => simp at ne
  | @insert D s _ ih =>
    have d : D ∈ insert D s := by simp
    have hd := hs D d
    by_cases se : s = ∅
    · subst s; exact P.first_del hd hh g
    by_cases h : V ≤ D
    · exact Eventually.of_forall fun i => P.piece_empty i d h _ _
    have n := Finset.nonempty_iff_ne_empty.mpr se
    obtain ⟨L, m⟩ := id n
    have sub := Finset.subset_insert D s
    have hyp := hs.subset sub
    have p := ih n hyp (g.sub sub)
    by_cases q : V ⊓ D ≤ L
    · filter_upwards [p, P.redundant m q] with i p r using r _ _ p
    have k : ¬ V ⊓ D ≤ H := fun e => q (by rw [(g.inf d).avoids e]; exact bot_le)
    filter_upwards [p, ih n hyp ((g.inf d).sub sub), P.meet V D,
      P.aligned hd (hyp L m) (hh.switch hd h k) q] with i p pd e a
    rw [e, hd.cut h] at pd
    rw [exterior_insert]
    exact p.delete pd (a.shrink (P.outside i m))

lemma local_cut (ne : s.Nonempty) (hs : Hypers s)
    (hc : Hypers c) (hh : Hyper H) (g : General H V (c ∪ s)) :
    ∀ᶠ i in P.l, Piece _ (pdim V) (P.exterior i s)
      (P.flat i V) (P.total i (insert H c)) := by
  induction c using Finset.induction_on generalizing V with
  | empty =>
    rw [Finset.empty_union] at g
    simpa [total_singleton] using P.delete_all ne hs hh g
  | @insert D c _ ih =>
    rw [Finset.insert_union] at g
    have hd := hc D (by simp)
    by_cases h : V ≤ D
    · exact Eventually.of_forall fun i => Piece.of_le
        ((P.mono i h).trans (P.summand i (by simp)))
    have gd := g.inf (Finset.mem_insert_self D _)
    have hyp := hc.subset (Finset.subset_insert D c)
    have sub := Finset.subset_insert D (c ∪ s)
    filter_upwards [ih hyp (g.sub sub), ih hyp (gd.sub sub), P.meet V D] with i p q e
    rw [hd.cut h, e] at q
    rw [Finset.insert_comm, total_insert, sup_comm]
    exact p.cut q

/-! ## Lowering the dimension at a node -/

def region (i : P.I) (s pieces : Pack K ι) : (rel ι (P.S i)).Locus :=
  patch _ (P.exterior i s) (P.total i pieces)

lemma region_inside (i : P.I) {pieces t : Pack K ι} (h : Inside t pieces) :
    P.region i s t ≤ P.region i s pieces :=
  P.patch_mono i _ (P.inside i h)

lemma region_bot (i : P.I) {pieces : Pack K ι} {d : ℤ} (h : SmallDim pieces d)
    (n : d < 0) :
    P.region i s pieces = ⊥ := by
  rw [region, P.total_bot i h n, patch, SFT.Locus.closed_bot, bot_inf_eq]

theorem lower [Infinite K] (ne : s.Nonempty) (hs : Hypers s)
    {pieces incoming : Pack K ι} {d : ℤ} (h : SmallDim pieces d)
    (k : SmallDim incoming (d - 1)) (inc : Inside incoming pieces) :
    ∃ t, SmallDim t (d - 1) ∧ Inside t pieces ∧ Inside incoming t ∧
      ∀ᶠ i in P.l, PurePair d (P.region i s pieces) (P.region i s t) := by
  obtain ⟨c, H, hc, hh, g, small, in_c, lower, overlap⟩ := h.exists_cuts k s
  let r := insert H c
  refine ⟨_, small, crossCut_inside _ _, fun _ v => (inc _ v).crossCut (in_c _ v), ?_⟩
  have p : ∀ᶠ i in P.l, ∀ V ∈ pieces,
      Piece _ d (P.exterior i s) (P.flat i V) (P.total i r) := by
    refine pieces.eventually_all.mpr fun V v => ?_
    by_cases b : V = ⊥
    · exact Eventually.of_forall fun i => Piece.of_le (by rw [b, flat_bot]; exact bot_le)
    rcases (h _ v b).eq_or_lt with e|lt
    · rw [← e]; exact P.local_cut ne hs hc hh (g _ v)
    exact Eventually.of_forall fun i => Piece.of_le (P.caught i (lower _ v lt))
  have m : ∀ᶠ i in P.l, ∀ V ∈ pieces, ∀ W ∈ pieces,
      P.flat i (V ⊓ W) = P.flat i V ⊓ P.flat i W :=
    pieces.eventually_all.mpr fun _ _ => pieces.eventually_all.mpr fun _ _ => P.meet _ _
  filter_upwards [p, m, P.total_cross pieces (insert H c)] with i p m e
  rw [region, region, e]
  exact Piece.sup pieces _ p fun V v W w n => by
    rw [← m V v W w]
    exact P.caught i (overlap V v W w n)

end Shrink

/-! ## Projective diagrams -/

structure PMat (R : Type) [CommRing R] where
  idx : Type
  [ft : Fintype idx]

namespace PMat

attribute [instance] ft

variable {R R' : Type} [CommRing R] [CommRing R']

structure Hom (X Y : PMat R) where
  mat : Matrix Y.idx X.idx R
  split : MatInj mat

variable {X Y Z : PMat R}

lemma ext₀ {f g : Hom X Y} (e : f.mat = g.mat) : f = g := by
  cases f; cases g; congr

instance : Category (PMat R) where
  Hom := Hom
  id _ := ⟨1, MatInj.one⟩
  comp f g := ⟨_, g.split.mul f.split⟩
  id_comp _ := ext₀ (Matrix.mul_one _)
  comp_id _ := ext₀ (Matrix.one_mul _)
  assoc _ _ _ := ext₀ (Matrix.mul_assoc ..).symm

@[ext] lemma Hom.ext {f g : X ⟶ Y} (e : f.mat = g.mat) : f = g := ext₀ e

lemma id_mat (X : PMat R) [d : DecidableEq X.idx] : (𝟙 X : X ⟶ X).mat = 1 := by
  obtain rfl : d = fun _ _ => Classical.propDecidable _ := Subsingleton.elim ..
  rfl

lemma comp_mat (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).mat = g.mat * f.mat := rfl

@[implicit_reducible]
def along (φ : R →+* R') : PMat R ⥤ PMat R' where
  obj X := { idx := X.idx }
  map f := ⟨_, f.split.map φ⟩
  map_id _ := Hom.ext (Matrix.map_one φ (map_zero _) (map_one _))
  map_comp _ _ := Hom.ext (Matrix.map_mul ..)

@[implicit_reducible]
def projective (S : Scheme.{0}) : PMat Γ(S, ⊤) ⥤ SFT S where
  obj X := rel X.idx S
  map f := relMat _ f.split
  map_id _ := relMat_one
  map_comp _ _ := relMat_mul ..

@[implicit_reducible]
def proj (S : Scheme.{0}) (φ : R →+* Γ(S, ⊤)) : PMat R ⥤ SFT S := along φ ⋙ projective S

end PMat

variable [Field K]

structure Coeff (P : Shrink K) (R : Type) [CommRing R] where
  gen : R →+* K
  atStage : ∀ i, R →+* Γ(P.S i, ⊤)
  agrees : ∀ i, (P.gen i).comp (atStage i) = gen

/-- Projective space diagram presented over a common coefficient ring. -/
structure Scene (P : Shrink K) (J : Type) [SmallCategory J] where
  R : Type
  [ring : CommRing R]
  coeff : Coeff P R
  diag : J ⥤ PMat R

namespace Scene

attribute [instance] ring

variable {P : Shrink K} {J : Type} [SmallCategory J] (M : Scene P J)
  {j j' j'' : J}

abbrev Idx (j : J) := (M.diag.obj j).idx

def mat (f : j ⟶ j') : Matrix (M.Idx j') (M.Idx j) K :=
  (M.diag.map f).mat.map M.coeff.gen

lemma split (f : j ⟶ j') : MatInj (M.mat f) := (M.diag.map f).split.map _

lemma mat_comp (f : j ⟶ j') (g : j' ⟶ j'') :
    M.mat (f ≫ g) = M.mat g * M.mat f := by
  unfold mat; rw [Functor.map_comp, PMat.comp_mat, Matrix.map_mul]

abbrev space (i : P.I) := M.diag ⋙ PMat.proj (P.S i) (M.coeff.atStage i)

lemma flat_ar (f : j ⟶ j') (W : Plane K (M.Idx j')) :
    ∀ᶠ i in P.l, ∀ x, ((M.space i).map f).hom x ∈ P.flat i W ↔
      x ∈ P.flat i (pre (M.mat f) W) := by
  filter_upwards [P.preimage (M.mat f) W] with i h
  refine h _ ?_ ((M.diag.map f).split.map (M.coeff.atStage i))
  rw [mat, ← M.coeff.agrees i]
  rfl

def pull {J' : Type} [SmallCategory J'] (F : J' ⥤ J) : Scene P J' where
  R := M.R
  coeff := M.coeff
  diag := F ⋙ M.diag

/-- Hyperplane deletion data at each object, compatible with the arrows.
An object can have no deletions. -/
structure Opens where
  del : ∀ j, Pack K (M.Idx j)
  hypers : ∀ j, Hypers (del j)
  compat : ∀ {j j'} (f : j ⟶ j'), ∀ L ∈ del j', Caught (pre (M.mat f) L) (del j)

namespace Opens

variable {M} (d : M.Opens)

def onCharts : Prop := ∀ j, (d.del j).Nonempty

abbrev opens (i : P.I) (j : J) := P.exterior i (d.del j)


def Ok (i : P.I) : Prop :=
  ∀ {j j'} (f : j ⟶ j'), ∀ x ∈ d.opens i j, ((M.space i).map f).hom x ∈ d.opens i j'

lemma ok [FinCategory J] : ∀ᶠ i in P.l, d.Ok i := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun j' =>
    eventually_all.mpr fun f => ?_
  filter_upwards [(d.del j').eventually_all.mpr (fun L _ => M.flat_ar f L)] with i h
  intro x hx bad
  obtain ⟨L, m, l⟩ := (P.mem_total i _ _).mp bad
  exact hx (P.caught i (d.compat f _ m) ((h _ m x).mp l))

end Opens

/-! ## Covers of the whole scene -/

abbrev Pieces := ∀ j, Pack K (M.Idx j)

variable [FinCategory J] [Infinite K]

lemma choose_open (s : M.Pieces) :
    ∃ d : M.Opens, d.onCharts ∧
      ∀ j, ∀ D ∈ d.del j, ∀ V ∈ s j, V ≤ D → V = ⊥ := by
  let bad (j : J) := Finset.univ.biUnion fun k =>
    Finset.univ.biUnion fun f : k ⟶ j => (s k).image (push (M.mat f))
  choose H hyp _h avoid using fun j => avoid (bad j) ⊥
  let del (j : J) := Finset.univ.biUnion fun k =>
    Finset.univ.image fun f : j ⟶ k => pre (M.mat f) (H k)
  have mem (j : J) (D : Plane K (M.Idx j)) :
      D ∈ del j ↔ ∃ k, ∃ f : j ⟶ k, pre (M.mat f) (H k) = D := by simp [del]
  refine ⟨⟨del, ?_, ?_⟩, fun j => ⟨_, (mem _ _).mpr ⟨j, 𝟙 j, rfl⟩⟩, ?_⟩
  · intro j D d
    obtain ⟨k, f, rfl⟩ := (mem _ _).mp d
    exact (hyp k).pre _
  · intro j j' f D d
    obtain ⟨k, g, rfl⟩ := (mem _ _).mp d
    rw [← pre_mul, ← M.mat_comp]
    exact .mem ((mem _ _).mpr ⟨k, f ≫ g, rfl⟩)
  · intro j D d V v le
    obtain ⟨k, f, rfl⟩ := (mem _ _).mp d
    by_contra ne
    apply push_ne_bot (M.split f) ne
    refine le_bot_iff.mp (avoid k _ ?_ (push_le.mpr le))
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ j, Finset.mem_biUnion.mpr
      ⟨_, Finset.mem_univ f, Finset.mem_image_of_mem _ v⟩⟩

lemma cover_n (n : ℕ) (s : M.Pieces) (h : ∀ j, SmallDim (s j) (n-1)) :
    ∃ d : Fin n → M.Opens, (∀ a, (d a).onCharts) ∧
      ∀ᶠ i in P.l, ∀ j, ∀ x ∈ P.total i (s j), ∃ a, x ∈ (d a).opens i j := by
  induction n generalizing s with
  | zero =>
    refine ⟨Fin.elim0, fun a => Fin.elim0 a, Eventually.of_forall fun i j => ?_⟩
    rw [P.total_bot i (h j) (by decide)]
    exact fun x hx => False.elim hx
  | succ n ih =>
    obtain ⟨d, ok, av⟩ := M.choose_open s
    simp only [Nat.cast_succ, add_sub_cancel_right] at h
    obtain ⟨e, he, cov⟩ := ih _ (fun j => (h j).cross_avoidance (av j))
    let r : Fin (n+1) → M.Opens := Fin.cons d e
    refine ⟨r, fun a => ?_, ?_⟩
    · cases a using Fin.cases with
      | zero => simpa [r]
      | succ a => simpa [r] using he a
    filter_upwards [cov, eventually_all.mpr fun j => P.total_cross (s j) (d.del j)]
      with i c m j x hx
    by_cases k : x ∈ P.total i (d.del j)
    · obtain ⟨a, ha⟩ := c j x (by rw [m j]; exact ⟨hx, k⟩)
      exact ⟨a.succ, by simpa [r]⟩
    · exact ⟨0, by simpa [r] using (show x ∈ d.opens i j from k)⟩

lemma cover :
    ∃ n, ∃ d : Fin n → M.Opens, (∀ a, (d a).onCharts) ∧
      ∀ᶠ i in P.l, ∀ j, ∀ x, ∃ a, x ∈ (d a).opens i j := by
  obtain ⟨b, hb⟩ := (Set.finite_range (fun j => pdim (⊤ : Plane K (M.Idx j)))).bddAbove
  let n := b.toNat + 1
  have h (j) : SmallDim ({⊤} : Pack K (M.Idx j)) (n-1) := by
    intro V v _
    obtain rfl := Finset.mem_singleton.mp v
    exact (hb ⟨j, rfl⟩).trans (by unfold n; omega)
  obtain ⟨d, hc, e⟩ := M.cover_n n _ h
  refine ⟨_, d, hc, ?_⟩
  filter_upwards [e] with i hi j x
  apply hi
  rw [P.total_singleton, P.flat_top]
  trivial

end Scene

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre
