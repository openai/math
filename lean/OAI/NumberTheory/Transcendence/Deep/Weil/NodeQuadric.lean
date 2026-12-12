module

public import OAI.NumberTheory.Transcendence.Deep.Weil.NodeCone
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
public import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleProper
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
import Mathlib.Tactic.Ring

/-!
# Weil pencil: the projective quadric model

Smoothness and dimension via point charts over local rings. The open
defined by a unit coordinate `i` is parametrized by all coordinates except
`i` and its mate. We directly turn this into a stalk chart.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Scheme.IdealSheafData

namespace OAI.NumberTheory.Transcendence.Deep.Weil.Pencil.Node

variable {X Y : Scheme.{0}}

/-- A pointwise criterion for a stalk chart, on the portion `u` of the source:
points there are parametrized over `v` by chart coordinates. -/
lemma ofParam {ι : Type} (z : ι → X.Raw)
    (f : X ⟶ Y) [LocallyOfFinitePresentation f]
    (u : Set X) (v : Set Y) (h : u ⊆ f ⁻¹' v)
    (hparam : ∀ {A : Type} [CommRing A] [IsLocalRing A]
       (y : Y.pt A) (_ : y.support ∈ v) (w : ι → A),
       ∃! x : X.pt A, x.support ∈ u ∧ f.pt x = y ∧ ∀ i, x.eval (z i) = w i)
    {a : X} (ha : a ∈ u) : f.Chart a (fun i => z i a) := by
  rw [Scheme.Hom.chart_iff]
  refine ⟨.of_lift z (f.fpAt _) ?_, Scheme.Hom.unramCoord_of_pt_ext z ?_⟩
  · rintro A B _ _ _ _ p _ - - y a rfl e w hw
    have hy : y.support ∈ v := by rw [← y.support_map p, e]; exact h ha
    obtain ⟨b, hb, hby, hbw⟩ := (hparam y hy w).exists
    refine ⟨b, (hparam (f.pt a) (h ha) (p ∘ w)).unique
      ⟨by rwa [b.support_map], by rw [Scheme.pt.pt_map, hby, e],
       fun i => by rw [b.eval_map, hbw]; rfl⟩
      ⟨ha, rfl, fun i => (hw i).symm⟩, hby, hbw⟩
  · rintro A B _ _ _ _ p _ - - a b rfl e hf hw
    have hb : b.support = a.support := by rw [← b.support_map p, ← e, a.support_map]
    exact (hparam (f.pt a) (h ha) (fun i => a.eval (z i))).unique
      ⟨ha, rfl, fun _ => rfl⟩ ⟨hb.symm ▸ ha, hf.symm, fun i => (hw i).symm⟩

variable {d : ℕ}

section Algebra

variable {A : Type} [CommRing A]

lemma quad_mul (x : Coord d → A) (a : A) :
    quad (fun i => a * x i) = a ^ 2 * quad x := by
  rw [quad, quad, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private abbrev mate (i : Coord d) : Coord d := (!i.1,i.2)

private abbrev Free (i : Coord d) := {j : Coord d // j.2 ≠ i.2}

private lemma mate_ne (i : Coord d) : mate i ≠ i := by
  rcases i with ⟨_ | _, _⟩ <;> simp [mate]

private lemma or_free (i j : Coord d) :
    j = i ∨ j = mate i ∨ j.2 ≠ i.2 := by
  rcases i with ⟨_ | _, i⟩ <;> rcases j with ⟨_ | _, j⟩ <;>
    simp [mate, or_not]

private def rhs (i : Coord d) (x : Coord d → A) :=
  - ∑ j ∈ Finset.univ.erase i.2, x (false,j) * x (true,j)

private lemma quad_iff (i : Coord d) (x : Coord d → A) (h : x i = 1) :
    quad x = 0 ↔ x (mate i) = rhs i x := by
  rw [quad, rhs, ← Finset.add_sum_erase _ _ (Finset.mem_univ i.2), add_eq_zero_iff_eq_neg]
  rcases i with ⟨_ | _, i⟩ <;> simp [mate, h]

private lemma patch (i : Coord d) (w : Free i → A) :
    ∃! x : Coord d → A, x i = 1 ∧ quad x = 0 ∧ ∀ j : Free i, x j = w j := by
  let y (a : A) (j : Coord d) :=
    if h : j.2 ≠ i.2 then w ⟨j, h⟩ else if j = i then 1 else a
  let b := rhs i (y 0)
  have rhs_eq (x) (hx : ∀ j : Free i, x j = w j) : rhs i x = b := by
    unfold b rhs
    rw [neg_inj]
    apply Finset.sum_congr rfl
    intro j hj
    have hj := (Finset.mem_erase.mp hj).1
    simp [y, hj]
    exact congrArg₂ _ (hx ⟨_, hj⟩) (hx ⟨_, hj⟩)
  have hi : y b i = 1 := by simp [y]
  have hm : y b (mate i) = b := by simp [y, mate_ne]
  have hw (j : Free i) : y b j = w j := dite_eq_left j.property
  refine ⟨_, ⟨hi, (quad_iff _ _ hi).mpr (by rw [hm, rhs_eq _ hw]), hw⟩, ?_⟩
  rintro x ⟨h, hq, hx⟩
  funext j
  rcases or_free i j with rfl | rfl | hj
  · rw [hi, h]
  · rw [hm, (quad_iff _ _ h).mp hq, rhs_eq _ hx]
  · exact (hx ⟨j, hj⟩).trans (hw _).symm

private lemma card_free (i : Coord d) : Nat.card (Free i) = z d - 1 := by
  let e : {j : Coord d // j.2 = i.2} ≃ Bool :=
    ⟨fun j => j.1.1, fun b => ⟨(b, i.2),rfl⟩,
     fun j => Subtype.ext (Prod.ext rfl j.2.symm), fun _ => rfl⟩
  change Nat.card {j : Coord d // ¬j.2 = i.2} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_congr e]
  simp [Coord, z, Nat.sub_sub]

end Algebra

open PSpace

variable (R : Type) [CommRing R] (d : ℕ)

lemma quad_regular :
    (relO1 (Sp R) (Coord d) ^ 2).Reg (quad (relX (Sp R))) := by
  rw [sq]
  exact LineBundle.reg_sum (fun _ _ => (reg_relX _ _).mul (reg_relX _ _))

def quadIdeal : (Space R d).X.IdealSheafData :=
  (exists_ideal_line (quad_regular R d)).choose

/-- The projective quadric. -/
def Q : SchFT R := (Space R d).closedSub (quadIdeal R d)

def iq : Q R d ⟶ Space R d := (Space R d).closedImm _

instance : IsClosedImmersion (iq R d).hom := by
  unfold iq Q
  infer_instance

lemma stalk_ker_iq (x : (Space R d).X) :
    (iq R d).hom.ker.stalk x =
      Ideal.span ({quad (relX (Sp R)) x} : Set ((Space R d).X.Os x)) := by
  unfold iq Q
  rw [SFT.ker_closedImm]
  exact (exists_ideal_line (quad_regular R d)).choose_spec x

def direction : (Q R d).X ⟶ PSpace (Coord d) := (iq R d).hom ≫ prod.snd

lemma graph :
    prod.lift (Q R d).π (direction R d) = (iq R d).hom :=
  prod.hom_ext ((prod.lift_fst _ _).trans (iq R d).over.symm) (prod.lift_snd ..)

instance : IsProjective (Q R d).π :=
  ⟨_, inferInstance, direction R d, by rw [graph]; exact (inferInstance : IsClosedImmersion (iq R d).hom)⟩

lemma cut_quad : SFT.AffineCut (iq R d) := by
  refine ⟨inferInstance, ?_⟩
  have e : (iq R d).hom.ker.support.compl =
      (Space R d).X.unitOpen (quad (relX (Sp R))) := by
    ext x
    change x ∉ (iq R d).hom.ker.support ↔ _
    rw [mem_support_iff_stalk_ne_top, not_ne_iff, stalk_ker_iq]
    let a : (Space R d).X.Os x := quad (relX (Sp R)) x
    change Ideal.span ({a} : Set ((Space R d).X.Os x)) = ⊤ ↔ _
    exact (Ideal.span_singleton_eq_top (x := a)).trans
      (quad_regular R d).mem_unitOpen.symm
  rw [e]
  have : IsAffineHom (prod.snd : Sp R ⨯ PSpace (Coord d) ⟶ _) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' _ _) inferInstance
  have : (relO1 (Sp R) (Coord d)).IsAmple := (isAmple_O1 _).pull_affine _
  exact (this.pow (by decide)).isAffineOpen (Space R d).π (quad_regular R d)

instance : IsClosedImmersion (prod.lift (Q R d).π (direction R d)) := by
  rw [graph]
  exact (inferInstance : IsClosedImmersion (iq R d).hom)

lemma stalk_ker_graph (x : ↥(Sp R ⨯ PSpace (Coord d))) :
    (prod.lift (Q R d).π (direction R d)).ker.stalk x =
      Ideal.span {quad (relX (Sp R)) x} := by
  rw [graph]
  exact stalk_ker_iq R d x

lemma graph_le_ker (f : X ⟶ Sp R) (g : X ⟶ PSpace (Coord d)) :
    (prod.lift (Q R d).π (direction R d)).ker ≤ (prod.lift f g).ker ↔
    quad (fun i => g.rawMap (PSpace.X i)) = 0 := by
  rw [← comap_eq_bot_iff, ← le_bot_iff, le_iff_stalk]
  simp only [stalk_comap, stalk_ker_graph, stalk_bot, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_le_iff_mem, Ideal.mem_bot, ← Scheme.Hom.rawMap_apply, map_quad,
    prod_lift_rawMap_relX]
  exact (funext_iff).symm

lemma quad_direction :
    quad (fun i => (direction R d).rawMap (PSpace.X i)) = 0 :=
  (graph_le_ker R d (Q R d).π _).mp le_rfl

variable {R d}

lemma lift_direction (f : X ⟶ Sp R) (g : X ⟶ PSpace (Coord d))
    (h : quad (fun i => g.rawMap (PSpace.X i)) = 0) :
    ∃ q, q ≫ (Q R d).π = f ∧ q ≫ direction R d = g := by
  let q := IsClosedImmersion.lift _ _ ((graph_le_ker R d f g).mpr h)
  have e : q ≫ prod.lift (Q R d).π (direction R d) = prod.lift f g :=
    IsClosedImmersion.lift_fac ..
  exact ⟨q, by simpa only [Category.assoc, prod.lift_fst] using e =≫ prod.fst,
    by simpa only [Category.assoc, prod.lift_snd] using e =≫ prod.snd⟩

lemma ext_direction {q q' : X ⟶ (Q R d).X}
    (e : q ≫ (Q R d).π = q' ≫ (Q R d).π)
    (e' : q ≫ direction R d = q' ≫ direction R d) : q = q' := by
  rw [← cancel_mono (prod.lift (Q R d).π (direction R d))]
  apply prod.hom_ext <;> simp [e, e']

variable {A : Type} [CommRing A] [IsLocalRing A]

private lemma graph_iff (x : (Sp R ⨯ PSpace (Coord d)).pt A)
    (v : Coord d → A) (hv : Rep (Scheme.Hom.pt prod.snd x) v) :
    (∃ y, (prod.lift (Q R d).π (direction R d)).pt y = x) ↔ quad v = 0 := by
  rw [← eval_ker_eq_bot_iff, eval_eq, stalk_ker_graph, Ideal.map_span,
    Set.image_singleton, Ideal.span_singleton_eq_bot, ← x.eval_def, map_quad]
  obtain ⟨u, e⟩ := hv.exists_unit_smul ((hasCoords_relX (Sp R)).rep x)
  rw [← e, show quad (u • v) = _ from quad_mul v u]
  exact (u.isUnit.pow 2).mul_right_eq_zero

lemma equation_quad (R : Type) [CommRing R] (d : ℕ) : QuadEquation (iq R d) := by
  intro k _ x y v hv
  have h : (∃ q, (iq R d).hom.pt q = y.val) ↔ quad v = 0 := by
    rw [← graph]
    exact graph_iff _ _ hv
  refine Iff.trans ⟨?_, ?_⟩ h
  · rintro ⟨q, e⟩
    exact ⟨q.val, congrArg Subtype.val e⟩
  · rintro ⟨q, e⟩
    exact ⟨⟨q, by rw [← (iq R d).over, Scheme.pt.pt_comp, e, y.property]⟩, Subtype.ext e⟩

private lemma point_direction (f : (Sp R).pt A) (g : (PSpace (Coord d)).pt A)
    (v : Coord d → A) (hv : Rep g v) :
    (∃ q, (Q R d).π.pt q = f ∧ (direction R d).pt q = g) ↔ quad v = 0 := by
  let x : (Sp R ⨯ PSpace (Coord d)).pt A := ⟨prod.lift f.hom g.hom⟩
  have pf : Scheme.Hom.pt prod.fst x = f := Scheme.pt.ext (prod.lift_fst ..)
  have pg : Scheme.Hom.pt prod.snd x = g := Scheme.pt.ext (prod.lift_snd ..)
  rw [← graph_iff x v (pg.symm ▸ hv)]
  refine exists_congr fun q => ⟨?_, ?_⟩
  · rintro ⟨hf, hg⟩
    refine Scheme.pt.ext (show q.hom ≫ _ = prod.lift _ _ from prod.hom_ext ?_ ?_)
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst, ← hf]; rfl
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, ← hg]; rfl
  · intro h
    rw [← h, ← Scheme.pt.pt_comp, prod.lift_fst] at pf
    rw [← h, ← Scheme.pt.pt_comp, prod.lift_snd] at pg
    exact ⟨pf, pg⟩

private def freeCoord (i : Coord d) (j : Free i) : (Q R d).X.Raw :=
  (direction R d).rawMap ((PSpace (Coord d)).rawOf _ (ratio i j))

private def patchSet (i : Coord d) : Set (Q R d).X :=
  direction R d ⁻¹' (PSpace.chart i : Set _)

private lemma patchPoint (i : Coord d) (y : (Sp R).pt A) (w : Free i → A) :
    ∃! x : (Q R d).X.pt A,
      x.support ∈ patchSet i ∧ (Q R d).π.pt x = y ∧
      ∀ j, x.eval (freeCoord i j) = w j := by
  obtain ⟨v, ⟨vi, hv, ew⟩, uniq⟩ := patch i w
  have hi : IsUnit (v i) := vi.symm ▸ isUnit_one
  obtain ⟨g, hg⟩ := (unimod_of_isUnit hi).exists_pt
  obtain ⟨x, ex, rfl⟩ := (point_direction y g v hg).mpr hv
  have hx := hg.inChart_iff.mpr hi
  refine ⟨x, ⟨inChart_iff.mp hx, ex, fun j => ?_⟩, ?_⟩
  · rw [freeCoord, ← Scheme.pt.eval_pt, ← hx.normVec_eq_eval, ← ew]
    simpa only [vi, one_mul] using hg.mul_normVec hx j
  · rintro a ⟨ha, ea, ew⟩
    have hi : InChart ((direction R d).pt a) i := inChart_iff.mpr ha
    have eq := uniq _ ⟨hi.normVec_self, (point_direction y _ _ hi.rep).mp ⟨a, ea, rfl⟩,
      fun j => by rw [hi.normVec_eq_eval, Scheme.pt.eval_pt, ← ew]; rfl⟩
    have eh := (hi.rep).unique (eq.symm ▸ hg)
    exact Scheme.pt.ext (ext_direction (congrArg Scheme.pt.hom (ea.trans ex.symm))
      (congrArg Scheme.pt.hom eh))

lemma quad_smooth [IsNoetherianRing R] (x : (Q R d).X) :
    (Q R d).π.SmoothAt x ∧ (Q R d).π.rdim x + 1 = z d := by
  obtain ⟨i, hi⟩ := exists_mem_chart (direction R d x)
  have h := ofParam (freeCoord i) (Q R d).π (patchSet i) Set.univ
    (by simp) (fun y _ w => patchPoint i y w) (show x ∈ patchSet i from hi)
  refine ⟨h.smoothAt, ?_⟩
  rw [h.rdim, card_free]
  have := i.2.isLt
  unfold z
  omega

instance [IsNoetherianRing R] : Smooth (Q R d).π :=
  Scheme.Hom.smooth_iff_forall_smoothAt.mpr fun x => (quad_smooth x).1

end OAI.NumberTheory.Transcendence.Deep.Weil.Pencil.Node
