module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Atlas
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.EdgeRaw
public import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-! The projections of wall atlases have sections; fibers admit
paths; actors lift. These facts are used below to descend Hasse
sections from unbounded to finite precision. -/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG

variable {R : Roster} {S : Shape R} {l m : ℕ∞}
variable {n : ℕ} {E : Type} {A B : R.Alg}

def padGauge (hl : 0 < l) (x : Gauge n E (R.Jet l A)) :
    Gauge n E (R.Jet m A) :=
  Gauge.trunc m (Gauge.out hl x)

private lemma padGauge_low (hl : 0 < l) (h : l ≤ m) (x : Gauge n E (R.Jet l A)) :
    Gauge.map (JetRing.lower h) (padGauge hl x) = x :=
  (Gauge.lower_trunc h _).trans (Gauge.trunc_out ..)

/-- Section of forgetting digits. -/
def pad (S : Shape R) (hl : 0 < l) (m : ℕ∞) : S.atlas l ⟶ S.atlas m where
  app x i := (fun j ↦ padGauge hl ((x i).1 j), padGauge hl (x i).2)
  naturality {A B} f x := by
    have lem {n : ℕ} {E : Type} (y : Gauge n E (R.Jet l A)) :
        Gauge.map (R.jetMap m f) (padGauge hl y) =
        padGauge hl (Gauge.map (R.jetMap l f) y) := by
      unfold padGauge Ground.jetMap
      rw [Gauge.out_map, Gauge.trunc_map]
    exact funext fun _ ↦ Prod.ext (funext fun _ ↦ (lem _).symm) (lem _).symm

@[simp] lemma forget_pad (hl : 0 < l) (h : l ≤ m) (x : S.atlas l A) :
    (S.forget h).app ((S.pad hl m).app x) = x :=
  funext fun _ ↦ Prod.ext (funext fun _ ↦ padGauge_low hl h _) (padGauge_low hl h _)

private lemma lowLocal (hl : 0 < l) (h : l ≤ m) :
    IsLocalHom (JetRing.lower h : R.Jet m A →+* R.Jet l A) := by
  constructor
  intro x
  rw [JetRing.isUnit_iff hl, JetRing.residue_lower, ← JetRing.isUnit_iff]
  exact id

lemma liftActor (hl : 0 < l) (h : l ≤ m)
    {a : S.Actor l A} {q} (ha : a.Fits q) :
    ∃ b : S.Actor m A, b.Fits q ∧ Actor.lower h b = a := by
  have surj : Function.Surjective (JetRing.lower h : R.Jet m A →+* R.Jet l A) := by
    intro x
    exact ⟨JetRing.of x.out, by rw [JetRing.lower_of, JetRing.of_out]⟩
  have eq (k) : JetRing.lower h (S.tags m q k) = S.tags l q k := R.lower_tag ..
  choose b hb using fun i j ↦ Step.Edge.map_surjective surj (lowLocal hl h)
    (eq ⟨i,j⟩) (⟨_, ha i j⟩ : ((S.profile i).step j).Edge _)
  exact ⟨fun i ↦ (fun j ↦ (b i j).val, padGauge hl (a i).2), fun i j ↦ (b i j).property,
    funext fun i ↦ Prod.ext (funext fun j ↦ congrArg Subtype.val (hb i j)) (padGauge_low hl h _)⟩

private lemma gaugePath (hl : 0 < l) (h : l ≤ m) (t : R.Jet m B)
    (a b : B ⟶ A) (ht : R.jetMap m a t = 0) (hu : R.jetMap m b t = 1)
    (x y : Gauge n E (R.Jet m B))
    (eq : Gauge.map (JetRing.lower h) x = Gauge.map (JetRing.lower h) y) :
    ∃ z : Gauge n E (R.Jet m B),
      Gauge.map (JetRing.lower h) z = Gauge.map (JetRing.lower h) x ∧
      Gauge.map (R.jetMap m a) z = Gauge.map (R.jetMap m a) x ∧
      Gauge.map (R.jetMap m b) z = Gauge.map (R.jetMap m b) y := by
  let f : R.Jet m B →+* R.Jet l B := JetRing.lower h
  let z (e : E) := (x e).val + t • ((y e).val - (x e).val)
  have hz (e : E) : f.mapMatrix (z e) = f.mapMatrix (x e).val := by
    ext i j : 1
    have E' : f ((x e).val i j) = f ((y e).val i j) :=
      congrArg (fun w ↦ (w e).val i j) eq
    simp [z, E']
  have unit (e : E) : IsUnit (z e) := by
    have u := (Matrix.isUnit_iff_isUnit_det _).mp
      ((hz e).symm ▸ (x e).isUnit.map f.mapMatrix)
    apply Matrix.isUnit_iff_isUnit_det _ |>.mpr
    exact (lowLocal hl h).map_nonunit _ (by rw [RingHom.map_det]; exact u)
  refine ⟨fun e ↦ (unit e).unit, funext fun e ↦ Units.ext (hz e),
    funext fun e ↦ Units.ext ?_, funext fun e ↦ Units.ext ?_⟩
  · change (R.jetMap m a).mapMatrix (z e) = (R.jetMap m a).mapMatrix _
    ext : 1
    simp [z, ht]
  · change (R.jetMap m b).mapMatrix (z e) = (R.jetMap m b).mapMatrix _
    ext : 1
    simp [z, hu]


private lemma atlasPath (hl : 0 < l) (h : l ≤ m) (t : R.Jet m B)
    (a b : B ⟶ A) (ht : R.jetMap m a t = 0) (hu : R.jetMap m b t = 1)
    (x y : S.atlas m B) (eq : (S.forget h).app x = (S.forget h).app y) :
    ∃ z : S.atlas m B, (S.forget h).app z = (S.forget h).app x ∧
      (S.atlas m).map a z = (S.atlas m).map a x ∧
      (S.atlas m).map b z = (S.atlas m).map b y := by
  choose u hu₁ hu₂ hu₃ using fun i j ↦ gaugePath hl h t a b ht hu
    ((x i).1 j) ((y i).1 j) (congrArg (fun w ↦ (w i).1 j) eq)
  choose v hv₁ hv₂ hv₃ using fun i ↦ gaugePath hl h t a b ht hu
    (x i).2 (y i).2 (congrArg (fun w ↦ (w i).2) eq)
  exact ⟨fun i ↦ (u i, v i),
    funext fun i ↦ Prod.ext (funext (hu₁ i)) (hv₁ i),
    funext fun i ↦ Prod.ext (funext (hu₂ i)) (hv₂ i),
    funext fun i ↦ Prod.ext (funext (hu₃ i)) (hv₃ i)⟩

lemma pathForForget (hl : 0 < l) (h : l ≤ m) (ι : A ⟶ B) (a b : B ⟶ A)
    (ha : ι ≫ a = 𝟙 _) (hb : ι ≫ b = 𝟙 _) (t : R.Coord B)
    (ht : core.map R.p a t = 0) (hu : core.map R.p b t = 1)
    (x y : S.atlas m A) (eq : (S.forget h).app x = (S.forget h).app y) :
    ∃ z : S.atlas m B,
      (S.forget h).app z = (S.atlas l).map ι ((S.forget h).app x) ∧
      (S.atlas m).map a z = x ∧ (S.atlas m).map b z = y := by
  let t' : R.Jet m B := JetRing.of (WittVector.teichmuller R.p t)
  have t0 : R.jetMap m a t' = 0 := by
    simp [t', Ground.jetMap, JetRing.map_of, ht]
  have t1 : R.jetMap m b t' = 1 := by
    simp [t', Ground.jetMap, JetRing.map_of, hu]
  simpa [← Space.map_comp, ha, hb, Space.Hom.naturality] using
    atlasPath hl h t' a b t0 t1 ((S.atlas m).map ι x) ((S.atlas m).map ι y)
      (by rw [Space.Hom.naturality, Space.Hom.naturality, eq])

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
