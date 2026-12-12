module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Vector
public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological

/-!
# Points of projective space via line bundles

* `HasCoords` iff the sections evaluate to representative vectors at all local points
* An arbitrary ring point has a representative vector iff O(1) pulls back to a trivial line
* `Rep` corresponds exactly to `HasCoords` for the morphism from Spec
-/

public section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory

namespace AlgebraicGeometry.PSpace

variable {ι : Type} {T : Scheme.{0}} {f : T ⟶ PSpace ι} {s : ι → T.Raw}

section

variable {R : Type} [CommRing R] [IsLocalRing R]

theorem isUnit_eval_X (x : (PSpace ι).pt R) (i : ι) :
    IsUnit (x.eval (X i)) ↔ InChart x i := by
  rw [x.eval_def, isUnit_map_iff, isUnit_X, inChart_iff]

theorem rep_eval_X (x : (PSpace ι).pt R) :
    Rep x (fun i => x.eval (X i)) := by
  obtain ⟨i, hi⟩ := exists_inChart x
  refine hi.rep_iff.mpr ⟨(isUnit_eval_X x i).mpr hi, fun j => ?_⟩
  rw [hi.normVec_eq_eval]
  rw [← map_mul]
  apply x.eval_congr
  rw [Pi.mul_apply, (PSpace ι).rawOf_apply _ (inChart_iff.mp hi), X_mul_ratio]

theorem HasCoords.rep (h : HasCoords f s) (x : T.pt R) :
    Rep (f.pt x) (fun i => x.eval (s i)) := by
  obtain ⟨u, hu⟩ := h
  have : (fun i => x.eval (s i)) =
      (Units.map x.eval.toMonoidHom u) • (fun i => (f.pt x).eval (X i)) := by
    funext i
    change x.eval (s i) = x.eval u * (f.pt x).eval (X i)
    rw [x.eval_pt, ← hu, map_mul]
  rw [this]
  exact (rep_eval_X _).unit_smul _

theorem HasCoords.inChart_iff (h : HasCoords f s) (x : T.pt R) (i : ι) :
    InChart (f.pt x) i ↔ IsUnit (x.eval (s i)) :=
  (h.rep x).inChart_iff

theorem HasCoords.unimod (h : HasCoords f s) (x : T.pt R) :
    Unimod (fun i => x.eval (s i)) :=
  (h.rep x).unimod

theorem HasCoords.pt_eq (h : HasCoords f s) (x : T.pt R) :
    f.pt x = ofVec (fun i => x.eval (s i)) (h.unimod x) :=
  (h.rep x).ofVec_eq.symm

end

theorem HasCoords.rep_ptOs (h : HasCoords f s) (x : T) :
    Rep (f.pt (T.ptOs x)) (fun i => s i x) := by
  simpa only [Scheme.pt.eval_ptOs] using h.rep (T.ptOs x)

theorem hasCoords_of_rep_ptOs
    (h : ∀ x : T, Rep (f.pt (T.ptOs x)) (fun i => s i x)) : HasCoords f s :=
  (hasCoords_pull_X f).of_cross (fun x => (h x).unimod.exists_isUnit)
    (fun i j => funext fun x => ((hasCoords_pull_X f).rep_ptOs x).cross (h x) i j)

theorem hasCoords_iff_rep :
    HasCoords f s ↔ ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : T.pt R),
      Rep (f.pt x) (fun i => x.eval (s i)) :=
  ⟨fun h _ _ _ x => h.rep x, fun h => hasCoords_of_rep_ptOs (fun x => by
    simpa only [Scheme.pt.eval_ptOs] using h (T.ptOs x))⟩

variable {R : Type} [CommRing R] {x : (PSpace ι).pt R} {v : ι → R}

/-- Local test for unimodularity. -/
theorem unimod_of_local
    (h : ∀ {S : Type} [CommRing S] [IsLocalRing S] (g : R →+* S),
      Unimod (g ∘ v)) : Unimod v := by
  by_contra hn
  obtain ⟨m, _, hm⟩ := Ideal.exists_le_maximal _ hn
  let := Ideal.Quotient.field m
  obtain ⟨i, hi⟩ := (h (Ideal.Quotient.mk m)).exists_isUnit
  exact hi.ne_zero (Ideal.Quotient.eq_zero_iff_mem.mpr
    (hm (Ideal.subset_span (Set.mem_range_self i))))

theorem rep_of_local
    (h : ∀ {S : Type} [CommRing S] [IsLocalRing S] (g : R →+* S),
      Rep (x.map g) (g ∘ v)) : Rep x v :=
  ⟨unimod_of_local (fun g => (h g).unimod), fun g _ hi => (h g).mul_normVec hi⟩

theorem rep_iff_hasCoords :
    Rep x v ↔ HasCoords x.hom (fun i => Sp.raw (v i)) := by
  rw [hasCoords_iff_rep]
  constructor
  · intro h S _ _ y
    obtain ⟨g, rfl⟩ := Sp.ptEquiv.symm.surjective y
    change Rep (x.map g) (fun i => (Sp.pt g).eval _)
    simp only [Sp.eval_raw, Sp.toRingHom_pt]
    exact h.map g
  · intro h
    refine rep_of_local (fun g => ?_)
    simpa only [Sp.eval_raw, Sp.toRingHom_pt] using! h (Sp.pt g)

theorem Rep.hasCoords (h : Rep x v) : HasCoords x.hom (fun i => Sp.raw (v i)) :=
  rep_iff_hasCoords.mp h

theorem exists_rep_iff :
    (∃ v, Rep x v) ↔ (x.hom.lineMap (O1 ι)).Isomorphic 1 := by
  constructor
  · rintro ⟨_, h⟩
    exact h.hasCoords.lineMap_isomorphic (fun i y => (Sp.regAt_raw _ y).line)
  · rw [LineBundle.isomorphic_iff]
    rintro ⟨u, hu⟩
    have (i : ι) : ∃ a, Sp.raw a = u.val * x.hom.rawMap (X i) := by
      apply Sp.exists_raw
      apply LineBundle.RegOn.scheme
      rw [LineBundle.regOn_univ, ← hu]
      exact ((generates_pull_X x.hom).scale u).reg i
    choose v hv using this
    exact ⟨v, rep_iff_hasCoords.mpr ⟨u, fun i => (hv i).symm⟩⟩

theorem hasCoords_ofVec (hv : Unimod v) :
    HasCoords (ofVec v hv).hom (fun i => Sp.raw (v i)) :=
  (rep_ofVec v hv).hasCoords

/-- Representatives at a general ring point. -/
theorem HasCoords.rep_iff (h : HasCoords f s) (y : T.pt R) :
    Rep (f.pt y) v ↔ ∃ u : (Sp R).Rawˣ,
      ∀ i, u.val * y.hom.rawMap (s i) = Sp.raw (v i) := by
  rw [rep_iff_hasCoords]
  exact ⟨fun h' => (h.comp y.hom).exists_scale h',
    fun ⟨u, hu⟩ => (h.comp y.hom).scale_of u hu⟩

end AlgebraicGeometry.PSpace
