module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-! # Smooth coordinates as a lifting property of local points

`Coord.lift` lifts points along nilpotent thickenings of local rings,
with prescribed values for coordinates. `Chart.ext` gives uniqueness.
The converses use the same universe of test local rings as the schemes.

As an application, stability of both `Coord` and `Chart` under base change.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function

universe u

namespace RingHom

variable {R A : Type u} [CommRing R] [CommRing A]

lemma isLocalRing_of_thickening {D B : Type*} [CommRing D] [CommRing B]
    [IsLocalRing B] (p : D →+* B) (surj : Function.Surjective p) (h : IsNilpotent (ker p)) :
    IsLocalRing D := by
  have unit {x} (hx : IsUnit (p x)) : IsUnit x :=
    h.isUnit_quotient_mk_iff.mp ((isUnit_map_iff (quotientKerEquivOfSurjective surj) _).mp hx)
  have := p.domain_nontrivial
  exact ⟨fun {a b} hab ↦ (IsLocalRing.isUnit_or_isUnit_of_add_one
    (show p a + p b = 1 by rw [← map_add, hab, map_one])).imp unit unit⟩

lemma FormalCoord.of_lift_small [Nontrivial A] {ι : Type*} {z : ι → A} {f : R →+* A}
    (h : ∀ ⦃D : Type u⦄ [CommRing D] (p : D →+* A),
    Function.Surjective p → ker p ^ 2 = ⊥ → ∀ (r : R →+* D), p.comp r = f →
    ∀ v : ι → D, (∀ i, p (v i) = z i) →
    ∃ b : A →+* D, p.comp b = RingHom.id _ ∧ b.comp f = r ∧ ∀ i, b (z i) = v i) :
    f.FormalCoord z := by
  have : Small.{u} ι := by
    classical
    refine small_of_injective (f := z) fun i j hij ↦ ?_
    let p := (TrivSqZeroExt.fstHom A A A).toRingHom
    let v (k : ι) : TrivSqZeroExt A A := ⟨z k, if i = k then 1 else 0⟩
    obtain ⟨b, _, _, hb⟩ := h p (fun x ↦ ⟨⟨x, 0⟩, rfl⟩) (TrivSqZeroExt.kerIdeal_sq ..)
      ((algebraMap A _).comp f) (by ext; simp [p]) v (fun _ ↦ rfl)
    have hv : v i = v j := by rw [← hb, ← hb, hij]
    by_contra hn
    have : (1 : A) = 0 := by simpa [v, hn] using congrArg TrivSqZeroExt.snd hv
    exact one_ne_zero this
  let e := equivShrink.{u} ι
  suffices f.FormalCoord (z ∘ e.symm) by
    simpa [Function.comp_def] using this.restrict e.injective
  refine of_lift fun D _ p surj sq r hr v hv ↦ ?_
  obtain ⟨b, hp, hb, hz⟩ := h p surj sq r hr (v ∘ e)
    (fun i ↦ by simpa using hv (e i))
  exact ⟨b, hp, hb, fun i ↦ by simpa using hz (e.symm i)⟩

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {x : X} {ι : Type*} {z : ι → X.Raw}

open Scheme.pt
variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

omit [IsLocalRing A] in
private lemma ptOs_pt_map (r : X.Os x →+* A) :
    f.pt ((X.ptOs x).map r) = (S.ptOs (f x)).map (r.comp (f.mapOs x)) := by
  rw [pt_map, pt_ptOs, map_map]

private lemma eval_ptOs_map (r : X.Os x →+* A)
    (h : ((X.ptOs x).map r).support = x) (s : X.Raw) :
    ((X.ptOs x).map r).eval s = r (s x) := by
  rw [eval_def' _ _ h, evalOs'_ptOs_map]

lemma Coord.lift (z : ι → X.Raw) (hf : f.Coord x (fun i ↦ z i x))
    {p : B →+* A} (surj : Function.Surjective p) (nilp : IsNilpotent (RingHom.ker p))
    {r : S.pt B} {a : X.pt A} (hx : a.support = x) (hr : r.map p = f.pt a)
    (v : ι → B) (hv : ∀ i, p (v i) = a.eval (z i)) :
    ∃ b : X.pt B, b.map p = a ∧ f.pt b = r ∧ ∀ i, b.eval (z i) = v i := by
  have := IsLocalHom.of_surjective p surj
  have hs : r.support = f x := by rw [← support_map r p, hr, support_pt, hx]
  have hc : p.comp (r.evalOs' _ hs) = (a.evalOs' x hx).comp (f.mapOs x) := by
    apply ptOs_map_injective
    rw [← ptOs_pt_map, ← map_map, ptOs_map_evalOs', ptOs_map_evalOs', hr]
  obtain ⟨b, hp, hb, hz⟩ := hf.formal.lift surj nilp hc v
    (fun i ↦ (hv i).trans (eval_def' a x hx (z i)))
  have hm : ((X.ptOs x).map b).map p = a := by rw [map_map, hp, ptOs_map_evalOs']
  have hs' : ((X.ptOs x).map b).support = x := by rw [← support_map _ p, hm, hx]
  exact ⟨_, hm, by rw [ptOs_pt_map, hb, ptOs_map_evalOs'],
    fun i ↦ (eval_ptOs_map b hs' (z i)).trans (hz i)⟩

lemma pt_ext_of_unramCoord (z : ι → X.Raw)
    (hf : (f.mapOs x).UnramCoord (fun i ↦ z i x))
    {p : B →+* A} [IsLocalHom p] (nilp : IsNilpotent (RingHom.ker p))
    {a b : X.pt B} (hx : a.support = x) (hp : a.map p = b.map p)
    (he : f.pt a = f.pt b) (hz : ∀ i, a.eval (z i) = b.eval (z i)) :
    a = b := by
  have hy : b.support = x := by rw [← support_map b p, ← hp, support_map, hx]
  apply eq_of_evalOs' _ _ x hx hy
  apply hf.ext nilp
  · apply ptOs_map_injective
    rw [← map_map, ptOs_map_evalOs', ← map_map, ptOs_map_evalOs', hp]
  · apply ptOs_map_injective
    rw [← ptOs_pt_map, ptOs_map_evalOs', ← ptOs_pt_map, ptOs_map_evalOs', he]
  · intro i
    simpa only [eval_def' a _ hx, eval_def' b _ hy] using hz i

lemma Chart.ext (z : ι → X.Raw) (hf : f.Chart x (fun i ↦ z i x))
    {p : B →+* A} [IsLocalHom p] (nilp : IsNilpotent (RingHom.ker p))
    {a b : X.pt B} (hx : a.support = x) (hp : a.map p = b.map p)
    (he : f.pt a = f.pt b) (hz : ∀ i, a.eval (z i) = b.eval (z i)) :
    a = b :=
  pt_ext_of_unramCoord z hf.formal.unramCoord nilp hx hp he hz

lemma Coord.of_lift (z : ι → X.Raw) (fp : f.FPAt x)
    (h : ∀ ⦃A B : Type u⦄ [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
      (p : B →+* A) [IsLocalHom p], Function.Surjective p → RingHom.ker p ^ 2 = ⊥ →
      ∀ (r : S.pt B) (a : X.pt A), a.support = x → r.map p = f.pt a →
      ∀ v : ι → B, (∀ i, p (v i) = a.eval (z i)) →
      ∃ b : X.pt B, b.map p = a ∧ f.pt b = r ∧ ∀ i, b.eval (z i) = v i) :
    f.Coord x (fun i ↦ z i x) := by
  refine ⟨fp, .of_lift_small fun D _ p surj sq r hr v hv ↦ ?_⟩
  have := RingHom.isLocalRing_of_thickening _ surj ⟨2, sq⟩
  have := IsLocalHom.of_surjective p surj
  obtain ⟨b, hp, hb, hz⟩ := h p surj sq ((S.ptOs (f x)).map r) (X.ptOs x)
    (support_ptOs _) (by rw [map_map, hr, pt_ptOs]) v (fun i ↦ by simpa using hv i)
  have hs : b.support = x := by rw [← support_map b p, hp, support_ptOs]
  refine ⟨b.evalOs' x hs, ptOs_map_injective x ?_, ptOs_map_injective _ ?_,
    fun i ↦ (eval_def' b x hs (z i)).symm.trans (hz i)⟩
  · rw [← map_map, ptOs_map_evalOs', hp, map_id]
  · rw [← ptOs_pt_map, ptOs_map_evalOs', hb]

lemma unramCoord_of_pt_ext (z : ι → X.Raw)
    (h : ∀ ⦃A B : Type u⦄ [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
      (p : B →+* A) [IsLocalHom p], Function.Surjective p → RingHom.ker p ^ 2 = ⊥ →
      ∀ (a b : X.pt B), a.support = x → a.map p = b.map p →
      f.pt a = f.pt b → (∀ i, a.eval (z i) = b.eval (z i)) → a = b) :
    (f.mapOs x).UnramCoord (fun i ↦ z i x) := by
  refine .of_ext fun D _ p sq a b ha hb hab hz ↦ ?_
  have surj : Function.Surjective p := fun r ↦ ⟨a r, RingHom.congr_fun ha r⟩
  have := RingHom.isLocalRing_of_thickening _ surj ⟨2, sq⟩
  have := IsLocalHom.of_surjective p surj
  have hs : ((X.ptOs x).map a).support = x := by
    rw [← support_map _ p, map_map, ha, map_id, support_ptOs]
  have ht : ((X.ptOs x).map b).support = x := by
    rw [← support_map _ p, map_map, hb, map_id, support_ptOs]
  refine ptOs_map_injective x (h p surj sq _ _ hs (by rw [map_map, map_map, ha, hb])
    (by rw [ptOs_pt_map, ptOs_pt_map, hab]) fun i ↦ ?_)
  rw [eval_ptOs_map a hs, eval_ptOs_map b ht, hz]

lemma chart_iff {w : ι → X.Os x} :
    f.Chart x w ↔ f.Coord x w ∧ (f.mapOs x).UnramCoord w :=
  ⟨fun h ↦ ⟨h.coord, h.formal.unramCoord⟩, fun ⟨c, u⟩ ↦
    ⟨c.fpAt, RingHom.formalChart_iff.mpr ⟨c.formal, u⟩⟩⟩

lemma SmoothAt.lift (hf : f.SmoothAt x)
    {p : B →+* A} (surj : Function.Surjective p) (nilp : IsNilpotent (RingHom.ker p))
    {r : S.pt B} {a : X.pt A} (hx : a.support = x) (hr : r.map p = f.pt a) :
    ∃ b : X.pt B, b.map p = a ∧ f.pt b = r := by
  obtain ⟨b, hb, hb', -⟩ := Coord.lift Empty.elim (coord_empty.mpr hf)
    surj nilp hx hr Empty.elim isEmptyElim
  exact ⟨b, hb, hb'⟩

lemma EtaleAt.ext (hf : f.EtaleAt x)
    {p : B →+* A} [IsLocalHom p] (nilp : IsNilpotent (RingHom.ker p))
    {a b : X.pt B} (hx : a.support = x) (hp : a.map p = b.map p)
    (he : f.pt a = f.pt b) : a = b :=
  Chart.ext Empty.elim (chart_empty.mpr hf) nilp hx hp he isEmptyElim

variable {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {i : X' ⟶ X}
  {j : S' ⟶ S} {x' : X'}

omit [IsLocalRing A] in
private lemma pt_sq (sq : IsPullback i f' f j) (a : X'.pt A) :
    f.pt (i.pt a) = j.pt (f'.pt a) := by
  rw [← pt_comp, ← pt_comp, sq.w]

omit [IsLocalRing A] in
private lemma pt_sq_exists (sq : IsPullback i f' f j) {a : X.pt A} {r : S'.pt A}
    (he : f.pt a = j.pt r) : ∃ b, i.pt b = a ∧ f'.pt b = r :=
  ⟨⟨sq.lift a.hom r.hom (congrArg Scheme.pt.hom he)⟩,
    Scheme.pt.ext (sq.lift_fst ..), Scheme.pt.ext (sq.lift_snd ..)⟩

omit [IsLocalRing A] in
private lemma pt_sq_ext (sq : IsPullback i f' f j) {a b : X'.pt A}
    (he : i.pt a = i.pt b) (he' : f'.pt a = f'.pt b) : a = b :=
  Scheme.pt.ext (sq.hom_ext (congrArg Scheme.pt.hom he) (congrArg Scheme.pt.hom he'))

private lemma extend_raw (w : ι → X.Os x) :
    ∃ z : ι → X.Raw, (fun k ↦ z k x) = w := by
  choose z _ hz using (fun k ↦ X.exists_regAt (w k))
  exact ⟨z, funext hz⟩

lemma Coord.baseChange (sq : IsPullback i f' f j) {w : ι → X.Os (i x')}
    (hf : f.Coord (i x') w) :
    f'.Coord x' (i.mapOs x' ∘ w) := by
  obtain ⟨z, rfl⟩ := extend_raw w
  apply of_lift (fun k ↦ i.rawMap (z k)) (hf.fpAt.baseChange sq)
  intro A B _ _ _ _ p _ surj sq0 r a hx hr v hv
  obtain ⟨b, hp, hb, hz⟩ := hf.lift z surj ⟨2, sq0⟩ (a := i.pt a) (r := j.pt r)
    (show i a.support = _ by rw [hx]) (by rw [pt_sq sq, ← pt_map, hr]) v
    (fun k ↦ by rw [hv, eval_pt])
  obtain ⟨c, hc, hc'⟩ := pt_sq_exists sq hb
  refine ⟨c, pt_sq_ext sq (by rw [pt_map, hc, hp]) (by rw [pt_map, hc', hr]), hc',
    fun k ↦ ?_⟩
  rw [← eval_pt, hc, hz]

lemma unramCoord_baseChange (sq : IsPullback i f' f j) {w : ι → X.Os (i x')}
    (hf : (f.mapOs (i x')).UnramCoord w) :
    (f'.mapOs x').UnramCoord (i.mapOs x' ∘ w) := by
  obtain ⟨z, rfl⟩ := extend_raw w
  apply unramCoord_of_pt_ext (fun k ↦ i.rawMap (z k))
  intro A B _ _ _ _ p _ _ sq0 a b hx hp he hz
  refine pt_sq_ext sq (pt_ext_of_unramCoord z hf ⟨2, sq0⟩ ?_ ?_ ?_ ?_) he
  · rw [support_pt, hx]
  · rw [← pt_map, ← pt_map, hp]
  · rw [pt_sq sq, pt_sq sq, he]
  · intro k; rw [eval_pt, eval_pt, hz]

lemma Chart.baseChange (sq : IsPullback i f' f j) {w : ι → X.Os (i x')}
    (hf : f.Chart (i x') w) :
    f'.Chart x' (i.mapOs x' ∘ w) :=
  chart_iff.mpr ⟨hf.coord.baseChange sq, unramCoord_baseChange sq hf.formal.unramCoord⟩

end AlgebraicGeometry.Scheme.Hom
