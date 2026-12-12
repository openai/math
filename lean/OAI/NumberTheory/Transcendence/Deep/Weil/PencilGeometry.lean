module

public import OAI.NumberTheory.Transcendence.Deep.Weil.NodeSpec
import OAI.NumberTheory.Transcendence.Deep.Weil.PencilNodes
import OAI.NumberTheory.Transcendence.Deep.Weil.PencilSquare
import OAI.NumberTheory.Transcendence.Deep.Weil.PencilSections
import OAI.NumberTheory.Transcendence.Geo.Proj.Separates
import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleProper
import OAI.NumberTheory.Transcendence.Geo.Smooth.Morse
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim

/-!
# Pencil geometry

We construct the Lefschetz pencil. Given a pair (r,t) of sections,
cut Y out on X × P¹ by

    r b = t c

for homogeneous coordinates b,c. Suppose r,t are transverse and the
ratio r/t has the Morse property (over a given geometric point of the
base). Then:

* at t = 0, the map from Y to the projective line is smooth,
  by transversality;
* at t ≠ 0, also b ≠ 0. Here Y is locally the graph;
  we check it is étale over X and pulls back c/b to r/t.
  Thus the Morse condition transfers at points where the
  map to the line fails to be smooth.

In the setting of `Geometry`, we apply at k-points over the closed
point of the local base; this test suffices by properness.
-/

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Weil.Pencil

open Scheme Hom pt SFT

variable {S : Scheme.{0}} {k : Type} [Field k]

section

variable {A X L Y : Scheme.{0}}

private lemma graph_stalk
    (a : A ⟶ X) (l : A ⟶ L) (i : Y ⟶ A)
    (r t : X.Raw) (b c : L.Raw)
    (hi : i.IsHypersurface (a.rawMap r * l.rawMap b - a.rawMap t * l.rawMap c))
    (x : A) (ht : IsUnit (a.rawMap t x)) (hb : IsUnit (l.rawMap b x)) :
    i.ker.stalk x = Ideal.span {(l.rawMap (L.rinv b * c) - a.rawMap (r * X.rinv t)) x} := by
  rw [hi.stalk, ← Ideal.span_singleton_mul_right_unit (ht.neg.mul hb)
    ((l.rawMap (L.rinv b * c) - a.rawMap (r * X.rinv t)) x)]
  congr 2
  simp only [Pi.sub_apply, map_mul, rawMap_rinv, Pi.mul_apply]
  linear_combination
    - (a.rawMap r x) * (l.rawMap b x) * (mul_rinv ht) +
    (a.rawMap t x) * (l.rawMap c x) * (mul_rinv hb)

private lemma graph_at
    {a : A ⟶ X} {l : A ⟶ L} {f : X ⟶ S} {g : L ⟶ S}
    (pb : IsPullback a l f g)
    {i : Y ⟶ A} [IsClosedImmersion i] [LocallyOfFinitePresentation i]
    (y : Y.pt k)
    (u : X.Raw) (w : L.Raw)
    (hw : g.Chart (l (i y.support)) (fun _ : Unit ↦ w (l (i y.support))))
    (eq : i.ker.stalk (i y.support) =
      Ideal.span {(l.rawMap w - a.rawMap u) (i y.support)}) :
    (i ≫ a).EtaleAt y.support ∧
      (i ≫ l).rawMap w y.support = (i ≫ a).rawMap u y.support := by
  constructor
  · have hw' := hw.baseChange pb.flip
    have ht : a.Coord (i y.support)
        (fun _ : Unit ↦ (l.rawMap w - a.rawMap u) (i y.support)) :=
      Coord.of_tangent_eq (p := i.pt y) (fun _ ↦ l.rawMap w) (fun _ ↦ l.rawMap w - a.rawMap u)
        hw'.coord (fun v _ ↦ by simp)
    refine (ht.closed (i.fpAt _) (by rwa [Set.range_const])).etaleAt ?_
    have dim := hw'.rdim
    rw [ht.rdim_closed (by rwa [Set.range_const])] at dim
    omega
  · rw [comp_rawMap, comp_rawMap, RingHom.comp_apply, RingHom.comp_apply, ← sub_eq_zero,
      ← Pi.sub_apply, ← map_sub, rawMap_apply, ← RingHom.mem_ker, ← i.stalk_ker, eq]
    exact Ideal.mem_span_singleton_self _

private lemma transverse_coord
    {a : A ⟶ X} {l : A ⟶ L} {f : X ⟶ S} {g : L ⟶ S}
    (pb : IsPullback a l f g) [Smooth f]
    (r t : X.Raw) (b c : L.Raw) (x : A.pt k)
    (tr : ∀ u v, ∃ w : f.Tangent (a.pt x),
      ((a.pt x).eval r = 0 → w.raw r = u) ∧ ((a.pt x).eval t = 0 → w.raw t = v))
    (ht : (a.pt x).eval t = 0)
    (hbc : (l.pt x).eval b ≠ 0 ∨ (l.pt x).eval c ≠ 0)
    (eq : x.eval (a.rawMap r * l.rawMap b - a.rawMap t * l.rawMap c) = 0) :
    l.Coord x.support
      (fun _ : Unit ↦ (a.rawMap r * l.rawMap b - a.rawMap t * l.rawMap c) x.support) := by
  rw [map_sub, map_mul, map_mul, ← eval_pt, ← eval_pt, ← eval_pt,
    ht, zero_mul, sub_zero] at eq
  rw [((f.smoothAt _).baseChange pb).coord_unit_iff x]
  intro hn
  have key (u v : k) : (l.pt x).eval b * u = (l.pt x).eval c * v := by
    obtain ⟨d,hr',ht'⟩ := tr u v
    obtain ⟨w,rfl⟩ := (bijective_dPt_of_isPullback (x := x) pb rfl).surjective d
    rw [dPt_raw] at hr' ht'
    specialize hn w
    rw [Tangent.raw_sub, Tangent.raw_mul, Tangent.raw_mul, sub_eq_zero] at hn
    simp only [Tangent.raw_base, mul_zero, zero_add, ← eval_pt, ht' ht] at hn
    rw [← hn]
    rcases mul_eq_zero.mp eq with h|h
    · rw [hr' h]
    · rw [h, zero_mul, zero_mul]
  rcases hbc with h|h
  · exact h (by simpa using key 1 0)
  · exact h (by simpa using (key 0 1).symm)

end

variable {X L Y : SFT S}

private noncomputable def equation (r t : X.X.Raw) (B : Fin 2 → L.X.Raw) :
    (X.prod L).X.Raw :=
  (fst X L).hom.rawMap r * (snd X L).hom.rawMap (B 0) -
    (fst X L).hom.rawMap t * (snd X L).hom.rawMap (B 1)

private noncomputable def ratio (B : Fin 2 → L.X.Raw) : L.X.Raw :=
  L.X.rinv (B 0) * B 1

private def IsParam (p : L.X.pt k) (w : L.X.Raw) : Prop :=
  L.π.Chart p.support (fun _ : Unit ↦ w p.support)

private lemma ratio_isParam [Smooth L.π]
    (p : L.X.pt k) (B : Fin 2 → L.X.Raw) (h : L.π.JetSeparatesAt p.support B)
    (hd : L.π.rdim p.support = 1) (hb : p.eval (B 0) ≠ 0) :
    IsParam p (ratio B) := by
  have hu := (isUnit_map_iff p.evalOs _).mp (isUnit_iff_ne_zero.mpr hb)
  have e := (mul_comm ..).trans (mul_rinv hu)
  refine (L.π.smoothAt _).chart_of_injective_raw p (fun _ ↦ ratio B)
    (by simp [hd]) fun v hv ↦ ?_
  refine (h.mul_left (u := L.X.rinv (B 0)) (IsUnit.of_mul_eq_one _ e) p rfl v 0 ?_).1
  intro j
  rw [zero_mul]
  fin_cases j
  · exact (v.raw_congr (t := 1) e).trans (by simp)
  · exact hv ()

private structure RecordsCritical (a : Y ⟶ X) (l : Y ⟶ L)
    (t u : X.X.Raw) (w : L.X.Raw) (y : Y.X.pt k) : Prop where
  unit : (a.hom.pt y).eval t ≠ 0
  critical : X.π.Critical (a.hom.pt y) u
  value : (a.hom.pt y).eval u = (l.hom.pt y).eval w
  param : IsParam (l.hom.pt y) w
  transfer : X.π.Morse (a.hom.pt y) u → Y.π.Morse y (l.hom.rawMap w)

private lemma critical_transfer
    (a : Y ⟶ X) (l : Y ⟶ L)
    (t u : X.X.Raw) (w : L.X.Raw) (y : Y.X.pt k)
    (smooth : Y.π.SmoothAt y.support)
    (unit : (a.hom.pt y).eval t ≠ 0)
    (hw : IsParam (l.hom.pt y) w)
    (et : a.hom.EtaleAt y.support)
    (e : l.hom.rawMap w y.support = a.hom.rawMap u y.support)
    (bad : ¬ l.hom.SmoothAt y.support) :
    RecordsCritical a l t u w y where
  unit := unit
  param := hw
  critical := (et.critical_map_iff a.over rfl).mp
    ((not_not.mp (mt (smoothAt_iff_not_critical l.over y smooth w hw).mpr bad)).congr e)
  value := by rw [eval_pt, eval_pt, y.eval_def, y.eval_def, e]
  transfer h := ((et.morse_map_iff a.over rfl).mpr h).congr e.symm

private def SmoothDim (Y : SFT S) (d : ℕ) (y : Y.X) : Prop :=
  Y.π.SmoothAt y ∧ Y.π.rdim y = d

private lemma local_pencil [Smooth X.π] [Smooth L.π]
    {s : S.pt k} {r t : X.X.Raw} {B : Fin 2 → L.X.Raw}
    (tr : Transverse s r t) (hj : ∀ x, L.π.JetSeparatesAt x B)
    {i : Y ⟶ X.prod L} [LocallyOfFinitePresentation i.hom]
    (hi : i.hom.IsHypersurface (equation r t B))
    (d : ℕ) (hd : ∀ x, X.π.rdim x = d) (hdL : ∀ x, L.π.rdim x = 1)
    (y : Y.pt s) :
    SmoothDim Y d y.val.support ∧
    (¬ (i ≫ snd _ _).hom.SmoothAt y.val.support →
      RecordsCritical (i ≫ fst _ _) (i ≫ snd _ _) t (r * X.X.rinv t) (ratio B) y.val) := by
  let p := fst X L
  let q := snd X L
  let z := i.pt y
  have := hi.closed
  have sq := prod_pb X L
  have eq : z.val.eval (equation r t B) = 0 := hi.eval_zero y.val
  have hbc : (q.pt z).val.eval (B 0) ≠ 0 ∨ (q.pt z).val.eval (B 1) ≠ 0 := by
    obtain ⟨j,hu⟩ := (hj (q.pt z).val.support).exists_isUnit
    have := (hu.map (q.pt z).val.evalOs).ne_zero
    fin_cases j
    · exact .inl this
    · exact .inr this
  by_cases ht : (p.pt z).val.eval t = 0
  · have co : q.hom.Coord (i.hom y.val.support)
        (fun _ : Unit ↦ equation r t B (i.hom y.val.support)) :=
      transverse_coord sq r t (B 0) (B 1) z.val (tr (p.pt z)) ht hbc eq
    have sm : (i ≫ q).hom.SmoothAt y.val.support :=
      co.closed (i.hom.fpAt _) (by rw [hi.stalk, Set.range_const])
    refine ⟨?_, fun h ↦ (h sm).elim⟩
    generalize y.val.support = v at sm co ⊢
    rw [SmoothDim, ← (i ≫ q).over]
    refine ⟨sm.comp (L.π.smoothAt _), ?_⟩
    rw [sm.rdim_comp (L.π.smoothAt _), hdL, ← show Nat.card Unit = 1 by simp,
      comp_hom, ← co.rdim_closed (by rw [hi.stalk, Set.range_const]),
      rdim_baseChange sq, hd]
  · have hb : (q.pt z).val.eval (B 0) ≠ 0 := by
      rcases hbc with h|h
      · exact h
      have e : (p.pt z).val.eval r * (q.pt z).val.eval (B 0) =
          (p.pt z).val.eval t * (q.pt z).val.eval (B 1) := by
        rw [equation, map_sub, map_mul, map_mul, sub_eq_zero] at eq
        simpa only [pt_val, eval_pt] using eq
      exact right_ne_zero_of_mul (e.symm ▸ mul_ne_zero ht h)
    have hw := ratio_isParam (q.pt z).val B (hj _) (hdL _) hb
    obtain ⟨et,e⟩ := graph_at sq (i := i.hom) y.val (r * X.X.rinv t) (ratio B) hw
      (graph_stalk p.hom q.hom i.hom r t (B 0) (B 1) hi _
        ((p.hom.isUnit_rawMap ..).mpr
          ((isUnit_map_iff (p.pt z).val.evalOs _).mp (isUnit_iff_ne_zero.mpr ht)))
        ((q.hom.isUnit_rawMap ..).mpr
          ((isUnit_map_iff (q.pt z).val.evalOs _).mp (isUnit_iff_ne_zero.mpr hb))))
    change (i ≫ p).hom.EtaleAt _ at et
    have sm : SmoothDim Y d y.val.support := by
      generalize y.val.support = v at et ⊢
      rw [SmoothDim, ← (i ≫ p).over]
      refine ⟨et.smoothAt.comp (X.π.smoothAt _), ?_⟩
      rw [et.smoothAt.rdim_comp (X.π.smoothAt _), et.rdim, zero_add, hd]
    refine ⟨sm, critical_transfer _ _ _ _ _ _ sm.1 ?_ ?_ et e⟩
    · rw [comp_hom, Scheme.pt.pt_comp]; exact ht
    · rw [comp_hom, Scheme.pt.pt_comp]; exact hw

private lemma lefschetz {s : S.pt k} {r t : X.X.Raw} {w : L.X.Raw}
    {i : Y ⟶ X.prod L} [IsClosedImmersion i.hom]
    (h : MorseRatio s r t)
    (rec' : ∀ y : Y.pt s, ¬ (i ≫ snd _ _).hom.SmoothAt y.val.support →
      RecordsCritical (i ≫ fst _ _) (i ≫ snd _ _) t (r * X.X.rinv t) w y.val) :
    Lefschetz (i ≫ snd _ _) s where
  localMorse y hy :=
    let H := rec' y hy
    ⟨w, H.param, H.transfer
      (h.morse ((i ≫ fst _ _).pt y) H.unit H.critical)⟩
  unique y y' hy hy' eq := by
    have H := rec' y hy
    have H' := rec' y' hy'
    have hx := h.unique ((i ≫ fst _ _).pt y) ((i ≫ fst _ _).pt y')
      H.unit H'.unit H.critical H'.critical
      (H.value.trans ((congrArg (fun z ↦ z.val.eval w) eq).trans H'.value.symm))
    rw [SFT.pt_comp, SFT.pt_comp] at eq hx
    exact Subtype.ext (i.hom.pt_injective (congrArg Subtype.val (prod_pt_ext hx eq)))

private lemma exists_pencil [IsAffine S] [IsLocallyNoetherian S]
    [IsProjective X.π] [Smooth X.π] [IsProjective L.π] [Smooth L.π]
    {M : X.X.Line} {N : L.X.Line} (hM : M.IsVeryAmple X.π) (hN : N.IsVeryAmple L.π)
    {s : S.pt k} {r t : X.X.Raw} (hr : M.Reg r) (ht : M.Reg t) (h : GoodPair s r t)
    {B : Fin 2 → L.X.Raw} (hB : ∀ j, N.Reg (B j)) (hj : ∀ x, L.π.JetSeparatesAt x B)
    (d : ℕ) (hd : ∀ x, X.π.rdim x = d) (hdL : ∀ x, L.π.rdim x = 1) :
    ∃ (Y : SFT S) (i : Y ⟶ X.prod L), AffineCut i ∧ Lefschetz (i ≫ snd _ _) s ∧
      ∀ y : Y.pt s, SmoothDim Y d y.val.support := by
  have := projective_product X L
  have := IsProjective.isProper (X.prod L).π
  have ample := ((hM.baseChange (prod_pb X L)).comp hN).isAmple
  have reg : ((fst X L).hom.lineMap M * (snd X L).hom.lineMap N).Reg (equation r t B) :=
    ((hr.pull _).mul ((hB 0).pull _)).sub ((ht.pull _).mul ((hB 1).pull _))
  obtain ⟨Y,i,hi⟩ := (X.prod L).exists_isHypersurface reg
  have := hi.closed
  have loc := local_pencil h.transverse hj hi d hd hdL
  exact ⟨Y, i, ⟨hi.closed, hi.compl.symm ▸ ample.isAffineOpen (X.prod L).π reg⟩,
    lefschetz h.ratio (fun y ↦ (loc y).2), fun y ↦ (loc y).1⟩

open IsLocalRing

private lemma smoothDim_all [IsAlgClosed k] {R : Type} [CommRing R] [IsLocalRing R]
    (σ : R →+* k) [IsLocalHom σ]
    {Y : SchFT R} [IsProper Y.π]
    (d : ℕ) (hy : ∀ y : Y.pt (Sp.pt σ), SmoothDim Y d y.val.support)
    (y : Y.X) : SmoothDim Y d y := by
  by_contra bad
  let Z := {y | SmoothDim Y d y}ᶜ
  have hc : IsClosed Z := by
    apply IsOpen.isClosed_compl
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨sm,hd⟩
    exact (sm.eventually.and sm.eventually_rdim).mono fun _ h ↦ ⟨h.1, h.2.trans hd⟩
  let i := Y.cart (Sp.map σ)
  have him : closedPoint R ∈ Y.π '' Z :=
    (specializes_closedPoint (Y.π y)).mem_closed (Y.π.isClosedMap Z hc) ⟨_,bad,rfl⟩
  have him' : closedPoint k ∈ Sp.map σ ⁻¹' (Y.π '' Z) := by
    have e : Sp.map σ (closedPoint k) = closedPoint R :=
      Spec_closedPoint (f := CommRingCat.ofHom σ)
    change Sp.map σ (closedPoint k) ∈ Y.π '' Z
    rw [e]; exact him
  rw [← image_preimage_eq_of_isPullback i.pb] at him'
  obtain ⟨z,hz,-⟩ := him'
  obtain ⟨w,hw⟩ := exists_ratPt_mem ⟨z,hz⟩ (hc.preimage i.hom.continuous).isLocallyClosed
  exact hw (hy (i.ratEquiv w))

open Limits in
public theorem Geometry.assemblyStep [NodeResolution] : Geometry where
  exists_setup {R} _ _ _ _ {k} _ _ σ hs h2 X _ _ d _ hd := by
    have := IsLocalHom.of_surjective σ hs
    obtain ⟨M,r,t,hM,hr,ht,h⟩ := exists_pair σ hs X h2
    have hj : ∀ x, (Line R).π.JetSeparatesAt x (PSpace.relX (Sp R)) := by
      have : Mono (Limits.prod.lift Limits.prod.fst Limits.prod.snd :
          (Sp R ⨯ PSpace (Fin 2)) ⟶ _) := by
        rw [Limits.prod.lift_fst_snd]; infer_instance
      exact (PSpace.hasCoords_relX _).jetSeparatesAt Limits.prod.fst
    obtain ⟨Y,i,cut,lefschetz,hy⟩ := exists_pencil (L := Line R) hM
      (PSpace.isVeryAmple_relO1 _ _) hr ht h (PSpace.reg_relX _) hj d hd
      (fun _ ↦ by rw [PSpace.rdim_rel, Nat.card_fin])
    have := projective_product X (Line R)
    have := cut.projective
    have := IsProjective.isProper Y.π
    have all := smoothDim_all σ d hy
    have : Smooth Y.π := smooth_iff_forall_smoothAt.mpr fun y ↦ (all y).1
    exact exists_setup_of_lefschetz σ hs cut lefschetz fun y ↦ (all y).2

end OAI.NumberTheory.Transcendence.Deep.Weil.Pencil
