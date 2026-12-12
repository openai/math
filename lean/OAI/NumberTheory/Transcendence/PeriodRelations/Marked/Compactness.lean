module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.FrameModels
public import OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps.Stability
import OAI.NumberTheory.Transcendence.PeriodRelations.ConstructibleMaps.Ultrapower
import Mathlib.Data.Finsupp.Encodable
import OAI.NumberTheory.Transcendence.Groups.Affine.Locus
import OAI.NumberTheory.Transcendence.Effective.Semialgebraic

/-!
# Compactness over a function field

`Run` (a stream) tests behavior at points of models. Arbitrarily
large models, eventually along the ConstructibleMaps ultrafilter. A visit is an
evaluation at an embedded-field-point, together with gauge.

Stream compactness permits deducing statements uniformly on a
model by testing eventually:

* for a stream;
* for two streams that match semialgebraically, one consisting
  of generic points.

We also tune streams with lenses, matching the points in the
ultraproduct with a fixed generic point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open Filter ModelQ ConstructibleMaps Tame Cell Geo AlgebraicGeometry

structure Visit (A : Type) [CommRing A] where
  K : Type
  [fld : Field K]
  s : K →+* ℂ
  t : A →+* K
  g : Gauge s

attribute [instance] Visit.fld

abbrev Stage := Option ℕ

variable {k : Type} [Field k] [CharZero k]
  {M N : ModelQ k} {s : k →+* ℂ}

namespace Visit

variable {A : Type} [CommRing A] (v : Visit A)

abbrev c : A →+* ℂ := v.s.comp v.t
abbrev pt : (Sp A).pt ℂ := Sp.pt v.c

abbrev plain : Visit A := { v with g := 1 }

abbrev of {L : Type} [Field L] (s : L →+* ℂ) (t : A →+* L) (g : Gauge s) :
    Visit A where K := L; s := s; t := t; g := g

abbrev complex (t : A →+* ℂ) : Visit A := of (RingHom.id ℂ) t 1

abbrev res (v : Visit N) (e : M ≤ N) : Visit M :=
  of v.s (v.t.comp (into e)) v.g

lemma res_pt (v : Visit N) (e : M ≤ N) :
    (v.res e).pt = (Sp.map (into e)).pt v.pt :=
  (hol_pt_comp (rfl : v.c.comp (into e) = _)).symm

end Visit

abbrev ModelQ.point (M : ModelQ k) (s : k →+* ℂ) :
    (Sp M).pt ℂ := Sp.pt (s.comp M.inc)

lemma ModelQ.point_res (e : M ≤ N) (s : k →+* ℂ) :
    M.point s = (Sp.map (into e)).pt (N.point s) :=
  (Visit.of s N.inc 1).res_pt e

structure Run (k : Type) [Field k] [CharZero k] where
  visit (M : ModelQ k) : Stage → Visit M
  compat {M N : ModelQ k} (e : M ≤ N) :
    ∀ᶠ i in edge, (visit N i).res e = visit M i

namespace Run

abbrev pt (R : Run k) (M : ModelQ k) (i : Stage) := (R.visit M i).pt

def Match (L R : Run k) : Prop :=
  ∀ (M : ModelQ k) (p : (Sp M).pt ℂ → Prop), Step p →
    ∀ᶠ i in edge, p (L.pt M i) = p (R.pt M i)

lemma Match.agree [Tameness] {L R : Run k} (h : Match L R)
    {α : Type*} {f : (Sp M).pt ℂ → α} (hf : Step f) :
    ∃ a : α, (∀ᶠ i in edge, f (L.pt M i) = a) ∧
      ∀ᶠ i in edge, f (R.pt M i) = a := by
  obtain ⟨a,ha⟩ := hf.stabilize ConstructibleMaps.uf (L.pt M)
  exact ⟨a,ha,(h M _ (hf.map (· = a))).mp (ha.mono fun _ hl e => e.mp hl)⟩

/-- Stream at generic points with trivial gauges. -/
abbrev gen (t : Stage → k →+* ℂ) : Run k where
  visit M i := Visit.of (t i) M.inc 1
  compat _ := .of_forall fun _ => rfl

/-- Set gauges to identity. -/
abbrev plain (R : Run k) : Run k where
  visit M i := (R.visit M i).plain
  compat e := (R.compat e).mono fun _ h => congrArg Visit.plain h

def hom (R : Run k) (M : ModelQ k) (l : Lens) : M →+* ℂ :=
  l.q.comp (RingHom.pi fun i => (R.visit M i).c)

lemma hom_res (R : Run k) (l : Lens) (e : M ≤ N) :
    (R.hom N l).comp (into e) = R.hom M l := by
  refine RingHom.ext fun x => (l.eq_iff _ _).mpr ?_
  exact (R.compat e).mono fun _ h => congrArg (fun v => v.c x) h

lemma injective (R : Run k) (l : Lens) (M : ModelQ k) :
    Function.Injective (R.hom M l) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hn
  obtain ⟨N,e,u⟩ := exists_unit M x hn
  rw [← R.hom_res l e] at hx
  exact (u.map (R.hom N l)).ne_zero hx

def aligned (R : Run k) (s : k →+* ℂ) (l : Lens) : Prop :=
  ∀ M : ModelQ k, R.hom M l = s.comp M.inc

private lemma extends_inc {f : M →+* ℂ} (hf : Function.Injective f) :
    ∃ g : k →+* ℂ, g.comp M.inc = f :=
  ⟨IsFractionRing.lift hf,RingHom.ext (IsFractionRing.lift_algebraMap hf)⟩

lemma exists_aligned (R : Run k) (s : k →+* ℂ) :
    ∃ l, R.aligned s l := by
  obtain ⟨l⟩ := (inferInstance : Nonempty Lens)
  rcases isEmpty_or_nonempty (ModelQ k) with h | ⟨⟨M⟩⟩
  · exact ⟨l,fun m => isEmptyElim m⟩
  obtain ⟨σ,hσ⟩ := Groups.conjugate_embeddings
    (f := (R.hom M l).toRatAlgHom)
    (g := (s.comp M.inc).toRatAlgHom)
    (R.injective l M) (s.injective.comp M.injective)
  let l' := l.twist σ
  refine ⟨l', ?_⟩
  intro N
  let J := M ⊔ N
  obtain ⟨f,h⟩ := extends_inc (R.injective l' J)
  have res : ∀ {O : ModelQ k}, O ≤ J → f.comp O.inc = R.hom O l' := by
    intro O e
    rw [← inc_comp e, ← RingHom.comp_assoc,h,R.hom_res]
  have eq : f = s := by
    apply IsFractionRing.ringHom_ext (A := M)
    intro x
    exact (DFunLike.congr_fun (res le_sup_left) x).trans (hσ x)
  rw [← res le_sup_right,eq]

end Run

structure Tune (s : k →+* ℂ) extends Run k where
  lens : Lens
  aligns : toRun.aligned s lens

abbrev Tune.plain (r : Tune s) : Tune s where
  toRun := r.toRun.plain
  lens := r.lens
  aligns := r.aligns

lemma Tune.hom_eval (r : Tune s) (x : M) :
    r.lens.q (fun i => (r.visit M i).c x) = s (M.inc x) :=
  DFunLike.congr_fun (r.aligns M) x

/-! ## Compactness -/

namespace Run

private lemma countable_model : Countable (ModelQ k) := by
  rcases isEmpty_or_nonempty (ModelQ k) with h | ⟨⟨M⟩⟩
  · infer_instance
  have := M.countable
  choose g hg using fun N : ModelQ k => N.fg
  exact Function.Injective.countable (f := g) fun x y e =>
    x.ext (by rw [← hg x, ← hg y, e])

variable [Tameness]

private abbrev Trial (k : Type) [Field k] [CharZero k] :=
  Σ M : ModelQ k, {p : (Sp M).pt ℂ → Prop // Step p}

private lemma countable_step (M : ModelQ k) :
    Countable {p : (Sp M).pt ℂ → Prop // Step p} := by
  obtain ⟨n,u,hu,i⟩ := SASpace.exists_embedding ∅ ((Sp M).pt ℂ)
  have : Countable (MvPolynomial (Fin n) ℤ) := AddMonoidAlgebra.coeff_injective.countable
  choose f hf using fun p : {p : (Sp M).pt ℂ → Prop // Step p} =>
    (Effective.sa_iff_dnf_of_coords u hu i.injective p.val).mp p.property.sa
  exact Function.Injective.countable (f := f) fun p q e =>
    Subtype.ext (funext fun t => propext (by rw [← hf p t, ← hf q t,e]))

private lemma schedule (M : ModelQ k) :
    ∃ a : Stage → Finset (Trial k), ∀ w, ∀ᶠ i in edge, w ∈ a i := by
  classical
  let : Nonempty (Trial k) := ⟨⟨M,_,.const True⟩⟩
  have : Countable (ModelQ k) := countable_model
  have := countable_step (k := k)
  obtain ⟨f,h⟩ := exists_surjective_nat (Trial k)
  refine ⟨fun i => (Finset.range (i.getD 0)).image f,fun w => ?_⟩
  obtain ⟨m,rfl⟩ := h w
  change ∀ᶠ n in hyperfilter ℕ, f m ∈ (Finset.range n).image f
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop m)] with i hi
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)

private lemma select (M : ModelQ k) (a : Finset (Trial k)) :
    ∃ (N : ModelQ k) (_ : M ≤ N) (f : (Sp N).pt ℂ → (k →+* ℂ)), Step f ∧
      ∀ (w : Trial k), w ∈ a → ∃ e : w.1 ≤ N, ∀ v : Visit N,
        w.2.val (w.1.point (f v.pt)) = w.2.val (v.res e).pt := by
  have : Nonempty (ModelQ k) := ⟨M⟩
  obtain ⟨J,m,c⟩ := ((eventually_ge_atTop M).and
    (eventually_all.mpr fun w : a => eventually_ge_atTop w.val.1)).exists
  let g (x : (Sp J).pt ℂ) (w : a) :=
    w.val.2.val ((Sp.map (into (c w))).pt x)
  have hg : Step g := Step.pi fun w => w.val.2.property.comp (by sadef)
  have := J.complex
  let F := Function.invFun (g ∘ J.point)
  obtain ⟨N,e,h⟩ := ((eventually_ge_atTop J).and (eventually_step
    (hg.map fun z => g (J.point (F z)) = z)
    (fun s => Function.apply_invFun_apply (f := g ∘ J.point)))).exists
  refine ⟨N,m.trans e,_,(hg.map F).comp (g := (Sp.map (into e)).pt) (by sadef), fun w hw => ?_⟩
  refine ⟨(c ⟨w,hw⟩).trans e, fun v => ?_⟩
  have hh := congrFun (h e v.pt) ⟨w,hw⟩
  rw [← v.res_pt e] at hh ⊢
  rw [point_res (c ⟨w,hw⟩)]
  rw [show (v.res ((c ⟨w,hw⟩).trans e)).pt = ((v.res e).res (c ⟨w,hw⟩)).pt by rfl,
    Visit.res_pt (v.res e)]
  exact hh

/-- To prove an assertion pairing *any* visit with a generic point
selected semialgebraically, it suffices to prove it eventually on
matching streams. -/
theorem compact (P : (k →+* ℂ) → Visit M → Prop)
    (h : ∀ (t : Stage → k →+* ℂ) (R : Run k),
      Match (gen t) R → ∀ᶠ i in edge, P (t i) (R.visit M i)) :
    ∃ (N : ModelQ k) (e : M ≤ N) (f : (Sp N).pt ℂ → (k →+* ℂ)), Step f ∧
      ∀ v : Visit N, P (f v.pt) (v.res e) := by
  classical
  by_contra! bad
  obtain ⟨a,ha⟩ := schedule M
  choose N e f hf using fun i => select M (a i)
  choose v hv using fun i => bad (N i) (e i) (f i) (hf i).1
  let t i := f i (v i).pt
  have big (O : ModelQ k) : ∀ᶠ i in edge, O ≤ N i :=
    (ha ⟨O,_,.const True⟩).mono fun i hi => ((hf i).2 _ hi).choose
  let R : Run k :=
    { visit := fun O i =>
        if h : O ≤ N i then (v i).res h else (gen t).visit O i
      compat := fun {J O} d => (big O).mono fun i hi => by
        rw [dite_eq_left hi,dite_eq_left (d.trans hi)]
        rfl }
  have match' : Match (gen t) R := by
    intro O p s
    filter_upwards [ha ⟨O,p,s⟩] with i hi
    obtain ⟨b,hb⟩ := (hf i).2 _ hi
    dsimp only [pt, R]
    rw [dite_eq_left b]
    exact hb (v i)
  obtain ⟨i,hi⟩ := (h t R match').exists
  dsimp only [R] at hi
  rw [dite_eq_left (e i)] at hi
  exact hv i hi

end Run

theorem Tune.compact [Tameness] (s : k →+* ℂ) (P : Visit M → Prop)
    (h : ∀ R : Tune s, ∀ᶠ i in edge, P (R.visit M i)) :
    ∃ (N : ModelQ k) (e : M ≤ N), ∀ v : Visit N, P (v.res e) := by
  obtain ⟨N,e,_,_,hh⟩ := Run.compact (fun _ => P) fun _ R _ =>
    let ⟨l,hl⟩ := R.exists_aligned s
    h ⟨R,l,hl⟩
  exact ⟨N,e,hh⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
