module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeApprox
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Reindexing

/-!
# Tensoring preserves subquotients

On volume-accurate pairs, tensoring preserves pulls and pushes (hence
merging too). More precisely, see hypotheses below. We work in the
left slot; symmetry follows from `lit_swap`.
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type} {W : Env ι} {d e f : Bulk ι} {X Y Z T : Frame ι} {R S : Reg ι}

variable [Sound]

namespace Rep

lemma prod_pull (p : Rep W d Z) (q : Rep W e Y)
    (X : Frame ι) (M : Mats Z X) (h : ∀ i, Inj (M i))
    (k : ∀ i, Inj (M i ⊗ₖ (1 : Matrix (Y i) _ ℂ))) :
    ((p.pull X M h).prod q).lat =
    (p.prod q).lat.pull (X.prod Y) _ k := by
  apply eq_of_forall_le_iff
  intro x
  obtain ⟨r,rfl⟩ := x.exists_rep
  constructor
  · intro h
    rw [Lat.le_pull]
    exact (((p.pull_lit ..).prod_left q).lat_arrow).pre h
  · rw [Lat.le_pull, lat_arrow]
    intro h
    obtain ⟨s,sr,h,v⟩ := h.shrink
    refine lat_le.mpr (Arrow.of_shrink sr ?_ v.ge)
    rw [lit_pull_prod]
    simpa

lemma prod_guard (p : Rep W d X) (s : Rep W d Z) (q : Rep W e Y)
    (M : Mats Z X) :
    ((p.guardAlong s M).prod q).lat =
    (p.prod q).lat.guardAlong (s.prod q).lat
      (fun i => M i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) := by
  rw [← guardAlong_lat]
  have e (u : Rep W (d*e) (X.prod Y)) :
      u.Lit ((p.guardAlong s M).prod q) 1 ↔
      u.Lit ((p.prod q).guardAlong (s.prod q) (fun i => M i ⊗ₖ 1)) 1 := by
    rw [lit_guard_prod, lit_guardAlong]
  exact le_antisymm ((e _).mp (lit_one _)).lat_le ((e _).mpr (lit_one _)).lat_le

lemma prod_merge (p : Rep W d X) (s : Rep W d Z) (q : Rep W e Y)
    (hy : DimFits W e Y) (M : Mats Z X)
    (a : p.Accurate q) (b : s.Accurate q)
    (g : (p.guardAlong s M).Accurate q) (m : (p.merge s M).Accurate q) :
    ((p.merge s M).prod q).lat =
    (p.prod q).lat.merge (s.prod q).lat
      (fun i => M i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) := by
  symm
  apply ShiftedLattice.eq_of_le_of_vol
  · rw [Lat.merge_le]
    refine ⟨((lit_merge_left ..).prod_left q).lat_arrow, ?_⟩
    simpa using! ((lit_merge_right p s M).prod_left q).lat_arrow

  · rw [eq_sub_of_add_eq (Lat.defect ..), ← prod_guard]
    rw [le_sub_iff_add_le, vol_lat, vol_lat, vol_lat, vol_lat,
      m, g, a, b, add_add_add_comm, cross_defect p s hy,
      add_comm (q.cross d Z), add_add_add_comm]

end Rep

lemma Lat.push_via_merge (x : Lat W d X) (Z : Frame ι)
    (M : Mats Z X) (hm : ∀ i, Surj (M i))
    (N : Mats X Z) (hn : ∀ i, Inj (N i))
    (h : ∀ i, M i * N i = 1) :
    x.push Z M hm = x.merge (x.pull Z N hn) M := by
  apply eq_of_forall_ge_iff
  intro y
  rw [push_le, merge_le, iff_self_and]
  intro a
  simpa only [h] using! a.comp (x.pull_arrow Z N hn)

omit [Sound] in
lemma split_surj (M : Mats Z X) (h : ∀ i, Surj (M i)) :
    ∃ N : Mats X Z, (∀ i, Inj (N i)) ∧ ∀ i, M i * N i = 1 := by
  choose v hv using fun i j => h i (Pi.single j 1)
  let N : Mats X Z := fun i => .of (fun x z => v i z x)
  have e i : M i * N i = 1 := by
    ext z j
    refine (congrFun (hv i j) z).trans ?_
    simp [Matrix.one_apply, Pi.single_apply]
  refine ⟨N, ?_,e⟩
  intro i a b hab
  replace hab := congrArg (M i *ᵥ ·) hab
  simpa [mulVec_mulVec,e] using hab

namespace Rep

lemma prod_push_aux (p : Rep W d X) (q : Rep W e Y) (hy : DimFits W e Y)
    (Z : Frame ι) (M : Mats Z X) (hm : ∀ i, Surj (M i))
    (N : Mats X Z) (hn : ∀ i, Inj (N i)) (h : ∀ i, M i * N i = 1)
    (a : p.Accurate q)
    (b : (p.pull Z N hn).Accurate q)
    (g : (p.guardAlong (p.pull Z N hn) M).Accurate q)
    (m : (p.merge (p.pull Z N hn) M).Accurate q) :
    ((p.push Z M hm).prod q).lat =
    (p.prod q).lat.push (Z.prod Y) (fun i => M i ⊗ₖ 1)
      (fun i => (hm i).kron Surj.one) := by
  have hi i : Inj (N i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) :=
    (hn i).kron (fun _ _ => by rw [one_mulVec, one_mulVec]; exact id)
  rw [Lat.push_via_merge _ _ _ _ _ hi (by intro i; simp [← mul_kronecker_mul, h]),
    ← prod_pull (h := hn), ← prod_merge _ _ _ hy _ a b g m]
  have l₁ : (p.push Z M hm).Lit (p.merge (p.pull Z N hn) M) 1 := by
    rw [push_lit]
    simpa using lit_merge_left p (p.pull Z N hn) M
  have l₂ : (p.merge (p.pull Z N hn) M).Lit (p.push Z M hm) 1 := by
    rw [merge_lit]
    exact ⟨by simpa using lit_push p Z M hm,
      by simpa [h] using! (lit_push p Z M hm).comp (pull_lit p Z N hn)⟩

  apply le_antisymm
  · simpa using! (l₁.prod_left q).lat_arrow
  · simpa using! (l₂.prod_left q).lat_arrow

lemma prod_shift (p : Rep W d X) (q : Rep W e Y) (c : ℝ) :
    ((p.shift c).prod q).lat = ShiftedLattice.shift (p.prod q).lat c := by
  rw [Lat.shift_eq]
  let I : Mats (X.prod Y) (X.prod Y) := fun i => dilation (W.t i) (-c) _
  have fwd : p.Lit (p.shift c) (fun i => dilation (W.t i) c _) := p.lit_push ..
  have bwd : (p.shift c).Lit p (fun i => dilation (W.t i) (-c) _) := by
    rw [shift, push_lit]
    simpa only [dilation_comp, add_neg_cancel, dilation_zero] using! lit_one p
  have e a i :
      dilation (W.t i) a (X i) ⊗ₖ (1 : Matrix (Y i) _ ℂ) =
      dilation (W.t i) a ((X.prod Y) i) := by
    simp [dilation, smul_kronecker]
  refine le_antisymm ?_ (Lat.push_le.mpr ?_)
  · have b : ((p.shift c).prod q).lat.Arrow (p.prod q).lat I := by
      simpa only [e] using (bwd.prod_left q).lat_arrow
    simpa only [I, dilation_comp, neg_add_cancel, dilation_zero] using!
      ((p.prod q).lat.arrow_push _ _ (fun i => Surj.dilation (W.t i) c _)).comp b
  · simpa only [e] using (fwd.prod_left q).lat_arrow

lemma push_track {p : Rep W d X} {q : Rep W d Y} {e : ∀ i, X i ≃ Y i}
    (h : ∀ i, (p.pp i).Track (q.pp i) (e i))
    (s : ∀ i, Surj ((e i).pmat ℂ)) :
    p.lat.push Y _ s = q.lat := by
  refine le_antisymm (Lat.push_le.mpr (lit_track h).lat_arrow) ?_
  simpa using! (p.lat.arrow_push Y _ s).comp (lit_track (fun i => (h i).symm)).lat_arrow

lemma eq_track {p q : Rep W d X}
    (h : ∀ i, (p.pp i).Track (q.pp i) (.refl _)) : p.lat = q.lat := by
  apply le_antisymm
  · simpa using! (lit_track h).lat_arrow
  · simpa using! (lit_track (fun i => (h i).symm)).lat_arrow

/-- At register scales, convenience spelling `prodR` (with
`(R.prod S).bulk` instead of `R.bulk * S.bulk`). -/
@[implicit_reducible]
def prodR (p : Rep W R.bulk R) (q : Rep W S.bulk S) :
    Rep W (R.prod S).bulk (R.prod S) :=
  (p.prod q).rescale (Pace.fits_of_eq (R.bulk_prod S).symm)

lemma prodR_congr [HasInterchange]
    {p p' : Rep W R.bulk R} {q q' : Rep W S.bulk S}
    (a : p.Accurate q) (b : p'.Accurate q')
    (h : p.lat = p'.lat) (k : q.lat = q'.lat) :
    (p.prodR q).lat = (p'.prodR q').lat := by
  simp only [prodR, rescale_lat]
  rw [prod_lat_congr a b (.reg ..) (.reg ..) h k]

lemma Accurate.vol_prodR {p : Rep W R.bulk R} {q : Rep W S.bulk S}
    (a : p.Accurate q) :
    ShiftedLattice.vol (p.prodR q).lat = ShiftedLattice.vol p.lat + ShiftedLattice.vol q.lat := by
  rw [vol_lat, vol_lat, vol_lat]
  suffices ∀ (d : Bulk ι) (h : R.bulk * S.bulk = d),
      ((p.prod q).rescale (Pace.fits_of_eq h)).vol = p.vol + q.vol from
    this _ (R.bulk_prod S).symm
  rintro _ rfl
  exact a.trans (by rw [cross_reg, cross_reg])

lemma prodR_inf (p p' : Rep W R.bulk R) (q : Rep W S.bulk S) :
    ((p.guardAlong p' 1).prodR q).lat = (p.prodR q).lat ⊓ (p'.prodR q).lat := by
  suffices ∀ (d : Bulk ι) (h : R.bulk * S.bulk = d),
      let r := Pace.fits_of_eq (P := W.toPace) h
      (((p.guardAlong p' 1).prod q).rescale r).lat =
        ((p.prod q).rescale r).lat ⊓ ((p'.prod q).rescale r).lat from
    this _ (R.bulk_prod S).symm
  rintro _ rfl
  simpa using! prod_guard p p' q 1

lemma prodR_shift (p : Rep W R.bulk R) (q : Rep W S.bulk S) (c : ℝ) :
    ((p.shift c).prodR q).lat = ShiftedLattice.shift (p.prodR q).lat c := by
  suffices ∀ (d : Bulk ι) (h : R.bulk * S.bulk = d),
      let r := Pace.fits_of_eq (P := W.toPace) h
      (((p.shift c).prod q).rescale r).lat = ShiftedLattice.shift ((p.prod q).rescale r).lat c from
    this _ (R.bulk_prod S).symm
  rintro _ rfl
  exact prod_shift p q c

lemma prodR_sup (p p' : Rep W R.bulk R) (q : Rep W S.bulk S)
    (a : p.Accurate q) (b : p'.Accurate q)
    (g : (p.guardAlong p' 1).Accurate q) (m : (p.merge p' 1).Accurate q) :
    ((p.merge p' 1).prodR q).lat = (p.prodR q).lat ⊔ (p'.prodR q).lat := by
  suffices ∀ (d : Bulk ι) (h : R.bulk * S.bulk = d),
      let r := Pace.fits_of_eq (P := W.toPace) h
      (((p.merge p' 1).prod q).rescale r).lat =
        ((p.prod q).rescale r).lat ⊔ ((p'.prod q).rescale r).lat from
    this _ (R.bulk_prod S).symm
  rintro _ rfl
  simpa using! prod_merge p p' q (.reg ..) 1 a b g m
