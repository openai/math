module

public import OAI.NumberTheory.Langlands.LatticeModifications.Splice
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Rim
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Atlas

/-!
# Animators: actors extended to affine motion

An actor is a change of frame at finite level. It comes with an
approximate linear action on the panel's tangents (cf. `Step.rim`).
We extend to *animators*: actors with correction matrices and
translation vectors. At precision `d` they act by the approximate
action plus `d` times the correction and translation.

The composition rule on animators is well-defined when the actor
inputs are multiples of `d²`.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped Matrix

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG Splice

variable {R : Roster} {l m : ℕ∞}
    {A B C : R.Alg}

abbrev Seat (S : Shape R) (j : S.Panel) := ((S.profile j.1).step j.2).UpperIdx

abbrev FlightBoard (S : Shape R) (A : R.Alg) :=
  (j : S.Panel) → Matrix (S.Seat j) (S.Seat j) (R.Coord A)

abbrev FlightBag (S : Shape R) (A : R.Alg) :=
  (j : S.Panel) → S.Seat j → R.Coord A

variable {S : Shape R}

def Actor.lead (a : S.Actor l A) (hl : 0 < l) : S.FlightBoard A :=
  fun j => Step.rim _ (Gauge.map (JetRing.residue hl) ((a j.1).1 j.2).1)


lemma Actor.lead_one (hl : 0 < l) (j : S.Panel) :
    lead (A := A) 1 hl j = 1 :=
  (congrArg _ (map_one (Gauge.map (JetRing.residue hl)))).trans (Step.rim_one _)

lemma Actor.lead_lower (h : m ≤ l) (a : S.Actor l A) (hm : 0 < m) :
    lead (lower h a) hm = lead a (hm.trans_le h) := by
  have r : (JetRing.residue hm).comp (JetRing.lower h) =
      (JetRing.residue (hm.trans_le h) : R.Jet l A →+* _) :=
    RingHom.ext fun _ => by rw [RingHom.comp_apply, JetRing.residue_eq, JetRing.coeff_lower,
      JetRing.residue_eq]
  funext j
  rw [lead, lead, ← r]
  rfl

lemma Actor.map_lead (hl : 0 < l) (a : S.Actor l A) (f : A ⟶ B) (j) :
    (core.map R.p f).hom.toRingHom.mapMatrix (lead a hl j) =
      lead (map f a) hl j := by
  have r : (core.map R.p f).hom.toRingHom.comp (JetRing.residue hl) =
      (JetRing.residue hl).comp (R.jetMap l f) := RingHom.ext fun _ => by
    rw [RingHom.comp_apply, RingHom.comp_apply, JetRing.residue_eq, JetRing.residue_eq,
      Ground.jetMap, JetRing.coeff_map]
  rw [lead,RingHom.mapMatrix_apply,Step.map_rim]
  exact congrArg (fun h => Step.rim _ (Gauge.map h ((a j.1).1 j.2).1)) r

section
variable {G : Ground} {A : G.Alg}

lemma residue_tag (hl : 0 < l) (q : G.Coord A) :
    JetRing.residue hl (G.tag l q) = -q := by
  rw [Ground.tag,map_sub,map_natCast,map_sub,map_natCast]
  rw [JetRing.residue_of]
  simp
  simpa only [map_natCast,map_zero] using congrArg (algebraMap G.k (G.Coord A)) (CharP.cast_eq_zero G.k G.p)

end


lemma Actor.Fits.lead_mul {a : S.Actor l A} {q : S.inputs A} (ha : a.Fits q)
    (hl : 0 < l) (b : S.Actor l A)
    {d : R.Coord A} (dq : ∀ j, d*d ∣ q j) (j) :
    cut (d*d) (lead a hl j * lead b hl j) =
      cut (d*d) (lead (a*b) hl j) := by
  let s := (S.profile j.1).step j.2
  let f := reduce (d*d)
  let g : R.Jet l A →+* _ := f.comp (JetRing.residue hl)
  let x : s.Edge (R.tag l (q j)) := ⟨(a j.1).1 j.2, ha _ _⟩
  have tg : g (R.tag l (q j)) = 0 := by
    rw [RingHom.comp_apply, residue_tag]
    exact reduce_zero.mpr (dvd_neg.mpr (dq j))
  let y := Step.Edge.map g tg x
  let z := Gauge.map g ((b j.1).1 j.2).1
  have formula (a : S.Actor l A) :
      cut (d*d) (lead a hl j) = s.rim (Gauge.map g ((a j.1).1 j.2).1) :=
    s.map_rim f _
  rw [map_mul, formula a, formula b, formula (a*b)]
  change _ = s.rim (Gauge.map g (((a j.1).1 j.2).1 * ((b j.1).1 j.2).1))
  rw [map_mul]
  exact (y.rim_mul z).symm


@[ext]
structure Animator (S : Shape R) (l : ℕ∞) (A : R.Alg) where
  a : S.Actor l A
  x : S.FlightBoard A
  r : S.FlightBag A

namespace Animator

instance : One (S.Animator l A) := ⟨⟨1,0,0⟩⟩

def map (f : A ⟶ B) (u : S.Animator l A) : S.Animator l B :=
  ⟨Actor.map f u.a, fun j => (core.map R.p f).hom.toRingHom.mapMatrix (u.x j),
    fun j i => R.line.map f (u.r j i)⟩

lemma map_id (u : S.Animator l A) : map (𝟙 _) u = u := by
  apply Animator.ext (Actor.map_id _)
  · exact funext fun _ => Matrix.ext fun _ _ => R.line.map_id _
  · exact funext fun _ => funext fun _ => R.line.map_id _

lemma map_comp (f : A ⟶ B) (g : B ⟶ C) (u : S.Animator l A) :
    map (f ≫ g) u = map g (map f u) :=
  Animator.ext (Actor.map_comp ..)
    (funext fun _ => Matrix.ext fun _ _ => R.line.map_comp ..)
    (funext fun _ => funext fun _ => R.line.map_comp ..)


lemma map_identity (f : A ⟶ B) : map f (1 : S.Animator l A) = 1 :=
  Animator.ext (map_one (Actor.map f))
    (funext fun _ => map_zero (core.map R.p f).hom.toRingHom.mapMatrix)
    (funext fun _ => funext fun _ => map_zero (core.map R.p f).hom)

def mat (u : S.Animator l A) (hl : 0 < l) (d : R.Coord A) : S.FlightBoard A :=
  fun j => fix d (u.a.lead hl j) (u.x j)

def Okay (u : S.Animator l A) (hl : 0 < l) (d : R.Coord A) (q : S.inputs A) : Prop :=
  u.a.Fits q ∧ ∀ j, IsUnit (u.mat hl d j)

def times (u v : S.Animator l A) (hl : 0 < l) (d : R.Coord A) : S.Animator l A :=
  ⟨u.a * v.a, fun j => join d (u.a.lead hl j) (v.a.lead hl j)
    ((u.a*v.a).lead hl j) (u.x j) (v.x j),
    fun j => u.mat hl d j *ᵥ v.r j + u.r j⟩

lemma mat_one (hl : 0 < l) (d : R.Coord A) (j : S.Panel) :
    mat 1 hl d j = 1 := by
  change fix d (Actor.lead 1 hl j) 0 = (1 : Matrix _ _ (R.Coord A))
  rw [fix, Actor.lead_one, smul_zero, add_zero]

lemma okay_one (hl : 0 < l) (d : R.Coord A) (q : S.inputs A) :
    Okay 1 hl d q :=
  ⟨Actor.fits_one _, fun j => by rw [mat_one]; exact isUnit_one⟩


/-- Composition, independently of division choices. -/
structure Mul (hl : 0 < l) (d : R.Coord A) (u v w : S.Animator l A) : Prop where
  a : w.a = u.a * v.a
  good (j) : Good d (u.a.lead hl j) (v.a.lead hl j)
    (w.a.lead hl j) (u.x j) (v.x j) (w.x j)
  r (j) : w.r j = u.mat hl d j *ᵥ v.r j + u.r j

variable {u v w : S.Animator l A} {hl : 0 < l} {d : R.Coord A} {q : S.inputs A}

lemma mat_map (f : A ⟶ B) (u : S.Animator l A) (hl : 0 < l) (d : R.Coord A) (j) :
    (core.map R.p f).hom.toRingHom.mapMatrix (u.mat hl d j) =
      (map f u).mat hl (R.line.map f d) j := by
  rw [mat, map_fix, Actor.map_lead]
  rfl

lemma Okay.map (h : u.Okay hl d q) (f : A ⟶ B) :
    (map f u).Okay hl (R.line.map f d) (S.inputs.map f q) :=
  ⟨h.1.map f, fun j => by rw [← mat_map]; exact (h.2 j).map _⟩

lemma Okay.mul (h : u.Okay hl d q) (hd : ∀ j, d*d ∣ q j) (v) :
    Mul hl d u v (times u v hl d) :=
  ⟨rfl, fun j => good_join (h.1.lead_mul hl v.a hd j) .., fun _ => rfl⟩

lemma Mul.mat (p : Mul hl d u v w) (j) :
    w.mat hl d j = u.mat hl d j * v.mat hl d j := (p.good j).lift

lemma Mul.okay (p : Mul hl d u v w) (hu : u.Okay hl d q) (hv : v.Okay hl d q) :
    w.Okay hl d q :=
  ⟨p.a.symm ▸ hu.1.mul hv.1, fun j => by rw [p.mat]; exact (hu.2 j).mul (hv.2 j)⟩

lemma Mul.map (p : Mul hl d u v w) (f : A ⟶ B) :
    Mul hl (R.line.map f d) (map f u) (map f v) (map f w) where
  a := by
    change Actor.map f w.a = _
    rw [p.a, map_mul]
    rfl
  good j := by
    have h := (p.good j).map (core.map R.p f).hom.toRingHom
    rw [Actor.map_lead,Actor.map_lead,Actor.map_lead] at h
    exact h
  r j := by
    rw [← mat_map]
    funext i
    change (core.map R.p f).hom.toRingHom (w.r j i) = _
    rw [p.r]
    simp only [Pi.add_apply, map_add, Matrix.mulVec, dotProduct, map_sum, map_mul]
    rfl

local instance reduced (G : Ground) (A : G.Alg) : IsReduced (G.Coord A) := by
  rw [isReduced_iff_pow_one_lt G.p (Fact.out : G.p.Prime).one_lt]
  intro x hx
  apply (pfrobEquiv _ G.p).injective
  rw [map_zero]
  exact hx

lemma Mul.unique (p : Mul hl d u v w) {z} (p' : Mul hl d u v z) : w = z := by
  have e := p.a.trans p'.a.symm
  refine Animator.ext e (funext fun j => ?_) (funext fun j => (p.r j).trans (p'.r j).symm)
  apply (p.good j).unique
  rw [e]; exact p'.good j

lemma left (hl : 0 < l) (d : R.Coord A) (u : S.Animator l A) : Mul hl d 1 u u where
  a := (one_mul _).symm
  good j := by
    rw [show (1 : S.Animator l A).a = 1 from rfl, Actor.lead_one]
    exact good_left ..
  r j := by rw [mat_one,Matrix.one_mulVec]; exact (add_zero _).symm

lemma right (hl : 0 < l) (d : R.Coord A) (u : S.Animator l A) : Mul hl d u 1 u where
  a := (mul_one _).symm
  good j := by
    rw [show (1 : S.Animator l A).a = 1 from rfl, Actor.lead_one]
    exact good_right ..
  r j := by
    rw [show (1 : S.Animator l A).r j = 0 from rfl, Matrix.mulVec_zero, zero_add]

lemma Mul.assoc {uw vw s t} (p : Mul hl d u v uw) (p' : Mul hl d uw w s)
    (m : Mul hl d v w vw) (m' : Mul hl d u vw t) : s = t := by
  have e : s.a = t.a := by rw [p'.a,p.a,m'.a,m.a,mul_assoc]
  refine Animator.ext e (funext fun j => ?_) (funext fun j => ?_)
  · exact (p.good j).assoc (p'.good j) (m.good j) (by rw [e]; exact m'.good j)
  · rw [p'.r,p.mat,p.r,m'.r,m.r,Matrix.mulVec_add,Matrix.mulVec_mulVec,add_assoc]

lemma Okay.exists_right_inverse (h : u.Okay hl d q) (hd : ∀ j, d*d ∣ q j) :
    ∃ v, v.Okay hl d q ∧ Mul hl d u v 1 := by
  have prep (j) : ∃ y, Good d (u.a.lead hl j) (u.a⁻¹.lead hl j) 1 (u.x j) y 0 :=
    exists_inverse (by rw [h.1.lead_mul hl u.a⁻¹ hd j, mul_inv_cancel, Actor.lead_one]) (h.2 j)
  choose y hy using prep

  let v : S.Animator l A :=
    ⟨u.a⁻¹, y, fun j => ((h.2 j).unit⁻¹).val *ᵥ (-u.r j)⟩
  have p : Mul hl d u v 1 := {
    a := (mul_inv_cancel _).symm
    good j := by
      rw [show (1 : S.Animator l A).a = 1 from rfl, Actor.lead_one]
      exact hy j
    r j := by
      change 0 = _ *ᵥ (((h.2 j).unit⁻¹).val *ᵥ _) + _
      rw [Matrix.mulVec_mulVec, show u.mat hl d j * ((h.2 j).unit⁻¹).val = 1 from
        (h.2 j).unit.mul_inv, Matrix.one_mulVec, neg_add_cancel]
  }
  refine ⟨v,⟨h.1.inv, fun j => ?_⟩, p⟩
  have e := (p.mat j).symm.trans (mat_one ..)
  refine ⟨(h.2 j).unit⁻¹, ?_⟩
  apply (h.2 j).mul_left_cancel
  exact ((h.2 j).unit.mul_inv).trans e.symm

lemma Mul.cancel (p : Mul hl d u v 1) (p' : Mul hl d v w 1) : w = u :=
  p.assoc (left ..) p' (right ..)

def rev (hl : 0 < l) (d : R.Coord A) (q : S.inputs A) (u : S.Animator l A) :
    S.Animator l A := by
  classical exact if h : ∃ v, v.Okay hl d q ∧ Mul hl d u v 1 then h.choose else 1

lemma Okay.rev (h : u.Okay hl d q) (hd : ∀ j, d*d ∣ q j) :
    (rev hl d q u).Okay hl d q ∧ Mul hl d u (rev hl d q u) 1 ∧ Mul hl d (rev hl d q u) u 1 := by
  have ex := h.exists_right_inverse hd
  unfold Animator.rev; rw [dite_eq_left ex]
  obtain ⟨h',p⟩ := ex.choose_spec
  obtain ⟨w,-,p'⟩ := h'.exists_right_inverse hd
  rw [p.cancel p'] at p'
  exact ⟨h',p,p'⟩

end Animator
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

