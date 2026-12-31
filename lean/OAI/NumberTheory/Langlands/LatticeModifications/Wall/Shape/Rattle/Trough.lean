module

public import OAI.NumberTheory.Langlands.AG.QIdeal.Span
import OAI.NumberTheory.Langlands.AG.SpaceResidue
import OAI.NumberTheory.Langlands.AG.SpaceScheme
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Antler

/-!
# Airlock charts, with standard lift of source matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle}

variable {A : Ordnance S} {m : ℕ} {B C : R.Alg}
variable (M : Model (Layer.plain S m) A.T)

def trail (S : Shape R) (h : 0 < (m:ℕ∞)) : S.atlas m ⟶ S.atlas ⊤ where
  app x i := (fun j => Gauge.trunc ⊤ (Gauge.out h ((x i).1 j)),
    Gauge.trunc ⊤ (Gauge.out h (x i).2))
  naturality {B C} f x := by
    have eq {n : ℕ} {E : Type} (g : Gauge n E (R.Jet m B)) :
        Gauge.trunc ⊤ (Gauge.out h (Gauge.map (R.jetMap m f) g)) =
          Gauge.map (R.jetMap ⊤ f) (Gauge.trunc ⊤ (Gauge.out h g)) := by
      rw [Ground.jetMap,Gauge.out_map,Gauge.trunc_map]
      rfl
    exact funext fun i => Prod.ext (funext fun j => eq _) (eq _)

/-- Base of the airlock. -/
abbrev trough := M.space ×ₛ S.inputs

namespace Trough

variable (h : 0 < (m:ℕ∞))

def water : trough M ⟶ R.line := prod.fst .. ≫ M.flexBase

def mist : trough M ⟶ S.inputs := prod.snd ..

def root : trough M ⟶ S.atlas ⊤ :=
  prod.fst .. ≫ M.map ≫ (Layer.plain S m).base ≫ trail S h

lemma left (x : trough M B) :
    (S.forget le_top).app ((root M h).app x) = (M.map.app x.1).2 := by
  have eq {n : ℕ} {E : Type} (g : Gauge n E (R.Jet m B)) :
      Gauge.map (JetRing.lower le_top) (Gauge.trunc ⊤ (Gauge.out h g)) = g :=
    (Gauge.lower_trunc ..).trans (Gauge.trunc_out ..)
  exact funext fun i => Prod.ext (funext fun j => eq _) (eq _)

def feed : trough M ⟶ S.inputs where
  app x := A.T.nudge A.N 0 ((water M).app x) x.2
  naturality f x := by erw [Hom.naturality, Trait.map_nudge]; rfl

def tooth (o : r.Spark A) (z : r.Hot) : QIdeal (trough M) where
  val x := z.burr (l := ⊤) (by simp)
    (core.proj R.p _ (o.peg z ((water M).app x)))
    ((S.page ⊤).app ((root M h).app x))
  naturality f x := by
    erw [z.burr_map, Hom.naturality, ← o.map_peg, Hom.naturality, Hom.naturality]
    congr 1
    exact congrArg (fun g => g.hom (o.peg z ((water M).app x))) (core.map_proj R.p f)

structure Bud (o : r.Spark A) (x : trough M B) : Prop where
  kindled : o.Kindled ((water M).app x) x.2
  pin (z) : ((tooth M h o z).val x).IsPrincipal

structure Froths (o : r.Spark A) (x : trough M B) (y : r.dst.atlas ⊤ B) : Prop
    extends Bud M h o x where
  joins : r.Joins ((feed M).app x) ((root M h).app x) y

variable {M h} {o : r.Spark A} {x : trough M B} {y : r.dst.atlas ⊤ B}

lemma Bud.map (g : Bud M h o x) (f : B ⟶ C) : Bud M h o ((trough M).map f x) where
  kindled := by rw [Hom.naturality]; exact g.kindled.map f
  pin z := by
    rw [QIdeal.naturality]
    obtain ⟨a,ha⟩ := (g.pin z).principal
    change _ = Ideal.span {a} at ha
    rw [ha, Ideal.map_span, Set.image_singleton]
    exact ⟨_,rfl⟩

lemma Froths.map (g : Froths M h o x y) (f : B ⟶ C) :
    Froths M h o ((trough M).map f x) ((r.dst.atlas ⊤).map f y) :=
  ⟨g.toBud.map f, by rw [Hom.naturality,Hom.naturality]; exact g.joins.map f⟩

def cap (M : Model (Layer.plain S m) A.T) : Set (trough M).Pt :=
  (QIdeal.spanOne (M.param.sec.pull prod.fst)).vanishing

lemma isClosed_cap : IsClosed (cap M) := QIdeal.isClosed_vanishing _

lemma mem_cap {p} : point x p ∈ cap M ↔ M.param.val x.1 ∈ p.asIdeal := by
  change (QIdeal.spanOne (M.param.sec.pull prod.fst)).val x ≤ _ ↔ _
  erw [QIdeal.val_spanOne,Ideal.span_singleton_le_iff_mem]
  rfl

private lemma proj_map (f : B ⟶ C) (t : R.Coord B) :
    core.proj R.p _ (R.line.map f t) = f (core.proj R.p _ t) :=
  congrArg (fun g => g.hom t) (core.map_proj R.p f)

lemma near_kindled (ho : o.Valid) (p : PrimeSpectrum B) (hp : point x p ∈ cap M) :
    Near p fun f =>
      o.Kindled (R.line.map f ((water M).app x)) (S.inputs.map f x.2) := by
  apply Near.all
  intro z
  let t : R.Coord B := (water M).app x
  refine ⟨core.proj R.p _ (o.chink z t x.2), ?_, ?_⟩
  · let f := toResidue p
    have hz : R.line.map f t = (0 : R.Coord (residueAlg p)) := by
      apply proj_injective_domain
      rw [proj_map,show core.proj R.p _ 0 = 0 from map_zero (core.proj R.p _).hom]
      have hr : core.proj R.p _ t ∈ p.asIdeal := mem_cap.mp hp
      rw [← primeMap_toResidue p ⊥] at hr
      exact hr
    have hu : IsUnit (f (core.proj R.p _ (o.chink z t x.2))) := by
      rw [← proj_map,o.map_chink,hz]
      exact (ho.chink_unit z _).map (core.proj R.p _).hom
    rw [← primeMap_toResidue p ⊥]
    exact hu.ne_zero
  · intro _ f h
    erw [← o.map_chink]
    apply core.isUnit_of_proj
    rw [proj_map]
    exact h

variable [ChartedAPI R.k]

lemma Bud.near_froths (solve : Exchange.LocalSolve) (room : Ballroom M) (ho : o.Valid)
    (g : Bud M h o x) (hx : IsChart x)
    (p : PrimeSpectrum B) (hp : point x p ∈ cap M) :
    Near p fun f =>
      IsChart ((trough M).map f x) → ∃ y, Froths M h o ((trough M).map f x) y := by
  have hc := room.total.charted
  have := Model.roof_perfect R hc hx
  have reg {C} {z : trough M C} (hz : IsChart z) :
      IsRegular (core.proj R.p _ ((water M).app z)) :=
    room.valid.roof_regular hc room.stream hz
  refine (ho.near_solution solve g.kindled p (mem_cap.mp hp) (reg hx)
    (x := (root M h).app x) g.pin).mono ?_
  intro C f hs hz
  have hr := reg hz
  rw [Hom.naturality] at hr
  obtain ⟨y,j⟩ := hs (Model.roof_perfect R hc hz) hr
  refine ⟨y,g.map f,?_⟩
  change r.Joins (A.T.nudge A.N 0 ((water M).app _) _) _ _
  rw [Hom.naturality,Hom.naturality]
  exact j

omit [ChartedAPI R.k] in
lemma near_bud (ho : o.Valid)
    (p : PrimeSpectrum B) (hp : point x p ∈ cap M)
    (pin : ∀ z, Near p fun f => ((tooth M h o z).val ((trough M).map f x)).IsPrincipal) :
    Near p fun f => Bud M h o ((trough M).map f x) :=
  ((near_kindled ho p hp).and (Near.all pin)).mono (fun _ g =>
    ⟨by rw [Hom.naturality]; exact g.1,g.2⟩)

lemma local_froths (solve : Exchange.LocalSolve) (room : Ballroom M) (ho : o.Valid)
    (pin : ∀ z {B} (x : trough M B) (p : PrimeSpectrum B), Near p fun f =>
      ((tooth M h o z).val ((trough M).map f x)).IsPrincipal)
    (q) (hq : q ∈ cap M) :
    ∃ (c : Chart (trough M)) (y : r.dst.atlas ⊤ c.A), q ∈ c.range ∧ Froths M h o c.x y := by
  have := room.total.qcSepScheme
  obtain ⟨B,x,hx,p,rfl⟩ := IsScheme.exists_chart q
  obtain ⟨s,hs,g⟩ := (near_bud ho p hq (fun z => pin z x p)).exists_away
  obtain ⟨p,rfl⟩ := exists_primeMap_toAway hs
  rw [← point_map] at hq ⊢
  have hx := hx.away s
  obtain ⟨t,ht,j⟩ := (g.near_froths solve room ho hx p hq).exists_away
  obtain ⟨p,rfl⟩ := exists_primeMap_toAway ht
  obtain ⟨y,j⟩ := j (hx.away t)
  exact ⟨⟨_,_,hx.away t⟩,_,⟨p,point_map ..⟩,j⟩

lemma finite_froths (solve : Exchange.LocalSolve) (room : Ballroom M) (ho : o.Valid)
    (pin : ∀ z {B} (x : trough M B) (p : PrimeSpectrum B), Near p fun f =>
      ((tooth M h o z).val ((trough M).map f x)).IsPrincipal) :
    ∃ (n : ℕ) (c : Fin n → Chart (trough M)) (y : ∀ i, r.dst.atlas ⊤ (c i).A),
      (∀ i, Froths M h o (c i).x (y i)) ∧ (∀ q ∈ cap M, ∃ i, q ∈ (c i).range) := by
  have := room.total.qcSepScheme
  choose c y mem fro using fun q : cap M =>
    local_froths solve room ho pin q.val q.property
  obtain ⟨s,hs⟩ := isClosed_cap.isCompact.elim_finite_subcover
    (fun q => (c q).range) (fun q => (c q).isOpen_range)
    (fun q hq => Set.mem_iUnion.mpr ⟨⟨q,hq⟩,mem ⟨q,hq⟩⟩)
  let e := Fintype.equivFin s
  refine ⟨_, fun i => c (e.symm i), fun i => y (e.symm i), fun i => fro _, ?_⟩
  intro q hq
  obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (hs hq)
  exact ⟨e ⟨i,hi⟩, by beta_reduce; rw [e.symm_apply_apply]; exact h⟩

end Trough
end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
