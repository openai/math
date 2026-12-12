module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Compare
import OAI.NumberTheory.Transcendence.Deep.Hurwitz.Cylinder
import OAI.NumberTheory.Transcendence.Deep.Tray.Product
import OAI.NumberTheory.Transcendence.Deep.Tray.Sub
import OAI.NumberTheory.Transcendence.Deep.Tray.ExtendLog
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Path objects for PD trays

* The explicit PD cylinder supplies paths reaching one element.
* Iterate to reach finitely many.
* A product, generated-subtray, and eventual equality argument lets us
  reach all simultaneously.

This completes the PD Poincaré lemma in `Tray.Compare`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u
open Tray

namespace Hurwitz.PathData

variable {T : Frame} (P : PathData T) {L : ℕ∞}

lemma H_EF {x} (h : x ∈ P.obj.EF L) : P.H x ∈ P.obj.EF L := by
  induction L using ENat.recTopCoe with
  | top =>
    obtain rfl : x = 0 := h
    exact P.H_zero
  | coe => exact P.H_F h

lemma dH_point (ha : T.At L) {x : P.obj} (hd : P.obj.d x ∈ P.obj.EF L)
    (z : T.J) :
    T.d ((P.point z).f (P.H x)) = (P.point z).f x - P.part x := by
  have k : (P.point z).f (P.H (P.obj.d x)) = 0 := (P.point z).EF_le_ker ha (P.H_EF hd)
  have h := congrArg (P.point z).f (P.dH x)
  rwa [map_add, (P.point z).map_d, k, add_zero, map_sub, P.point_base] at h

lemma same_H {A : Frame} {f : P.obj.Hom A} (h : f.IsCut L)
    (ha : T.At L) (z w : T.J) (i n) :
    ((h.lift (P.point z) ha).fil i).H n = ((h.lift (P.point w) ha).fil i).H n := by
  apply Cx.H_ext
  intro x hx
  obtain ⟨y, hy, hy', e⟩ := h.lifts_F_deg (A.filVal_mem x) (A.filVal_deg x)
  have hd : P.obj.d y ∈ P.obj.EF L :=
    h.eq_zero.mp (by rw [f.map_d, e]; exact (A.fil_cycle _).mp hx)
  rw [Cx.Hom.H_cl _ hx, Cx.Hom.H_cl _ hx, Cx.cl_eq_cl (hx.map _) (hx.map _),
    T.fil_bdry, map_sub, Frame.Hom.filVal_fil, Frame.Hom.filVal_fil, ← e, h.lift_f, h.lift_f]
  refine ⟨(P.point z).f (P.H y) - (P.point w).f (P.H y),
    sub_mem ((P.point z).map_mem (P.H_deg hy')) ((P.point w).map_mem (P.H_deg hy')),
    sub_mem ((P.point z).map_F (P.H_F hy)) ((P.point w).map_F (P.H_F hy)), ?_⟩
  rw [map_sub, P.dH_point ha hd, P.dH_point ha hd, sub_sub_sub_cancel_right]

end Hurwitz.PathData

namespace Tray.Span

variable {S : Tray.{u}} {L : ℕ∞}

/-- One element via PD cylinder → cut → log extension. -/
lemma reaches_one (ha : S.At L) (hs : S.Safe L) (x : S.J) : ∃ P : Span S L, P.Reaches x := by
  obtain ⟨P⟩ := (show Nonempty (Hurwitz.PathData S) from ⟨Hurwitz.pathData S⟩)
  let f := P.obj.toCut L
  have h : f.IsCut L := P.obj.toCut_isCut L
  let g := f.comp P.base
  have hu := (hs.map g).unitOK h.level
  let A := S.extendLog g hu
  let z (b : Bool) := cond b x 0
  have retract b : (h.lift (P.point (z b)) ha).comp g = .id _ :=
    Frame.Hom.ext fun y => (h.lift_f ..).trans (P.point_base _ y)
  let p (b : Bool) : A.Hom S :=
    Hom.desc (S.toExtend_strict g hu) (.id S) _ (retract b)
  have pv b : (p b).j (f.j P.var) = z b :=
    Subtype.ext ((Frame.Hom.congr_f0 (h.lift_comp _ ha) _).trans (P.point_var _))
  exact ⟨⟨A, h.level, S.toExtend g hu, p, fun b => Hom.desc_comp ..,
    P.same_H h ha _ _⟩, _, pv false, pv true⟩

/-- Iterate two spans. -/
def more (P : Span S L) (Q : Span P.obj L) : Span S L where
  obj := Q.obj
  level := Q.level
  base := Q.base.comp P.base
  p b := (P.p b).comp (Q.p b)
  retract b := by
    rw [Hom.comp_assoc, ← Hom.comp_assoc (Q.p b), Q.retract, Hom.id_comp, P.retract]
  same_H i n := by
    rw [Hom.comp_fil, Hom.comp_fil, Cx.Hom.comp_H, Cx.Hom.comp_H, P.same_H, Q.same_H]

lemma reaches_finset (ha : S.At L) (hs : S.Safe L) (s : Finset S.J) :
    ∃ P : Span S L, ∀ x ∈ s, P.Reaches x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨P, _⟩ := reaches_one ha hs 0
    exact ⟨P, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q, y, h₀, h₁⟩ := reaches_one P.level (P.base.safe hs) (P.base.j x)
    refine ⟨P.more Q, fun z hz => ?_⟩
    change ∃ w, (P.p false).j ((Q.p false).j w) = 0 ∧
        (P.p true).j ((Q.p true).j w) = z
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact ⟨y, by rw [h₀, map_zero], by rw [h₁, p_base_j]⟩
    · obtain ⟨w, k, k'⟩ := hP z hz
      exact ⟨Q.base.j w, by rw [p_base_j, k], by rw [p_base_j, k']⟩

end Tray.Span

open Filter
namespace Tray

lemma Closed.eventually {T : Tray} {I : Type*} {r : I → Set T} {s : I → Set T.log.M}
    (h : ∀ i, T.Closed (r i) (s i)) (l : Filter I) :
    T.Closed {x | ∀ᶠ i in l, x ∈ r i} {m | ∀ᶠ i in l, m ∈ s i} where
  zero := Eventually.of_forall (fun i => (h i).zero)
  one := Eventually.of_forall (fun i => (h i).one)
  add hx hy := Eventually.mp hy (Eventually.mono hx fun i => (h i).add)
  neg hx := Eventually.mono hx fun i => (h i).neg
  mul hx hy := Eventually.mp hy (Eventually.mono hx fun i => (h i).mul)
  sign hx := Eventually.mono hx fun i => (h i).sign
  d hx := Eventually.mono hx fun i => (h i).d
  dpow n _ hJ hx := Eventually.mono hx fun i => (h i).dpow n hJ
  inv hx := Eventually.mono hx fun i => (h i).inv
  oneM := Eventually.of_forall (fun i => (h i).oneM)
  mulM hx hy := Eventually.mp hy (Eventually.mono hx fun i => (h i).mulM)
  alpha hx := Eventually.mono hx fun i => (h i).alpha
  dlog hx := Eventually.mono hx fun i => (h i).dlog
  unit hx hy := Eventually.mp hy (Eventually.mono hx fun i => (h i).unit)
  ratio k hx hy := Eventually.mp hy (Eventually.mono hx fun i => (h i).ratio k)

namespace Span

variable {S : Tray.{u}} {L : ℕ∞} {I : Type*}

lemma same_H_eventually {T : Tray} (p : Bool → T.Hom S) (P : I → Span S L)
    (l : Filter I) [l.NeBot] (f : ∀ i, T.Hom (P i).obj)
    (h : ∀ b x, ∀ᶠ i in l, (p b).f x = ((P i).p b).f ((f i).f x))
    (k n) :
    ((p false).fil k).H n = ((p true).fil k).H n := by
  apply Cx.H_ext
  intro x hx
  obtain ⟨i, hi⟩ := (eventually_all.mpr (fun b => h b (T.filVal x))).exists
  have eq b :
      ((p b).fil k).H n (Cx.cl _ x) =
      (((P i).p b).fil k).H n (((f i).fil k).H n (Cx.cl _ x)) := by
    rw [Cx.Hom.H_cl _ hx, Cx.Hom.H_cl _ hx, Cx.Hom.H_cl _ (hx.map _)]
    exact congrArg _ (S.filVal_injective (hi b))
  rw [eq, eq, (P i).same_H]

lemma reaches_of_ambient (P : I → Span S L)
    (l : Filter I) [l.NeBot]
    {R : Tray.{u}} (ha : R.At L)
    (g : S.Hom R) (p : Bool → R.Hom S) (hr : ∀ b, (p b).comp g = .id S)
    (f : ∀ i, R.Hom (P i).obj) (hf : ∀ i, (f i).comp g = (P i).base)
    (y : S.J → R.J)
    (hp : ∀ b x, (p b).j (y x) = cond b x 0)
    (hy : ∀ b x, ∀ᶠ i in l, ((P i).p b).j ((f i).j (y x)) = cond b x 0) :
    ∃ Q : Span S L, ∀ x, Q.Reaches x := by
  let r := Set.range g.f ∪ Set.range (fun x => (y x).val.val)
  let s := Set.range g.map
  obtain ⟨T, a, h, e, e'⟩ := subtray_hull.{u} r s
    ((Shadows.range g).union (Shadows.range_deg0 (fun x => (y x).val)))
  obtain ⟨k, hk⟩ := h.exists_lift g
    (fun x => by rw [e]; exact R.subset_hullR r s (Or.inl ⟨x, rfl⟩))
    (fun m => by rw [e']; exact R.subset_hullM r s ⟨m, rfl⟩)
  refine ⟨⟨T, h.atLevel ha, k, fun b => (p b).comp a,
    fun b => by rw [Hom.comp_assoc, hk, hr],
    same_H_eventually (fun b => (p b).comp a) P l (fun i => (f i).comp a) ?_⟩, ?_⟩
  · intro b x
    let f' i := ((P i).p b).comp (f i)
    have eq i : (p b).comp g = (f' i).comp g := by
      rw [hr, Hom.comp_assoc, hf, retract]
    have c := Closed.eventually (fun i => (p b).closed_eq (f' i)) l
    have mem : a.f x ∈ R.hullR r s := by rw [← e]; exact ⟨x, rfl⟩
    refine c.hullR_sub ?_ ?_ mem
    · rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact Eventually.of_forall fun i => Hom.congr_f (eq i) x
      · exact (hy b x).mono fun i hi =>
          congrArg (fun z : S.J => z.val.val) ((hp b x).trans hi.symm)
    · rintro _ ⟨m, rfl⟩
      exact Eventually.of_forall fun i => Hom.congr_map (eq i) m
  · intro x
    have mem : (y x).val.val ∈ a.f '' Set.univ := by
      rw [Set.image_univ, e]
      exact R.subset_hullR r s (Or.inr ⟨x, rfl⟩)
    obtain ⟨z, -, hz⟩ := h.image_J mem
    have hv b : (p b).j (a.j z) = cond b x 0 := by rw [hz, hp]
    exact ⟨z, hv false, hv true⟩

lemma reaches_all (ha : S.At L) (hs : S.Safe L) :
    ∃ P : Span S L, ∀ x, P.Reaches x := by
  classical
  choose P hP using reaches_finset ha hs
  have ex (i) (x : S.J) : ∃ y, x ∈ i → ∀ b, ((P i).p b).j y = cond b x 0 := by
    by_cases hx : x ∈ i
    · obtain ⟨y, h, h'⟩ := hP i x hx
      exact ⟨y, fun _ => Bool.rec h h'⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose y hy using ex
  -- Product of the finite spans, with two extra factors for the endpoints
  let T : Bool ⊕ Finset S.J → Tray := Sum.elim (fun _ => S) (fun i => (P i).obj)
  let g : ∀ j, S.Hom (T j)
    | .inl _ => .id S
    | .inr i => (P i).base
  let z (x : S.J) : ∀ j, (T j).J
    | .inl b => cond b x 0
    | .inr i => y i x
  have ht : ∀ j, (T j).At L := Sum.rec (fun _ => ha) (fun i => (P i).level)
  refine reaches_of_ambient P atTop (family_at T ht) (toFamily g)
    (fun b => familyEval T (.inl b)) (fun b => familyEval_toFamily g (.inl b))
    (fun i => familyEval T (.inr i)) (fun i => familyEval_toFamily g (.inr i))
    (fun x => Frame.familyJ (fun j => (T j).toFrame) (z x)) (fun _ _ => rfl)
    (fun b x => (eventually_finset_mem_atTop x).mono fun i h => hy i x h b)

end Span

public theorem Poincare.assemblyStep : Poincare.{u} := ⟨Span.reaches_all⟩

end Tray
end OAI.NumberTheory.Transcendence
