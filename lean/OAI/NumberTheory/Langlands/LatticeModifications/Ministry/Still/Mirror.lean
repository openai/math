module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Still.Engaged.Engagement
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Bonus

/-!
# Single-slot readings

Common treatment of provincial and raw-single-slot almanacs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter Supply Costume Emission Lander Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {t : Terrain l y}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {σ : Script} {P : Plate l E σ}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}



namespace Still

variable {a : Still x U t} {H : Fleet R p} {Pch : Legend.Patch l}
  {dim : Finset ℕ → ℝ → ℝ}
  {v : s.Stays t.venue} {f g : Face}
  {lit : a.shot.run.Lit} {k : PIT.Dials I}

section Eye
variable (a : Still x U t) (H : Fleet R p) (v : s.Stays t.venue)

/-- Single-slot pricing with pointwise site relabeling. -/
structure Eye {X : Type*} (b : Bool → Booklet a.shot.h a.shot.b X)
    (loc : Bool → s.q.Pair → X) (dir : Bool → s.Pair → X) : Prop where
  link (d) : dir d = loc d ∘ Floor.fstSlot s d
  reg (d) (V) {A : Badges} (h : A.slots = {s.slot d}) :
    (b d).wallet V A =
    Spark.reg a.shot.series V a.shot.T (H.ore S) A (fun _ => loc d ∘ atOne v d h)

end Eye

omit [GenericKit] in
lemma restrict {J J'} (i : J ⊆ J') (d : Bool)
    (h : J = {s.slot d}) (h' : J' = s.slots) (p : t.venue.Pose J') :
    atOne v d h (p.restrict i) = Floor.fstSlot s d (v.both h' p) := by
  cases d <;> rfl

lemma eye_raw : a.Eye H v (a.floor H v e lit g k).raw (fun _ => id) (Floor.fstSlot s) where
  link _ := rfl
  reg d V _ h := a.reg H (atOne v d) V h

omit [GenericKit] in
lemma cast_site {q q' : l.Quake} (P : Province l) (h : q = q') (x : q.Pair) :
    P.site q x = P.site q' (Spire.castPair h x) := by cases h; rfl

lemma eye_province (P' : Province l) :
    a.Eye H v (fun d => a.shot.booklet H (P'.legend y (s.slot d)))
      (fun _ => P'.site s.q) (fun d => P'.site _ ∘ Floor.fstSlot s d) where
  link _ := rfl
  reg := by
    intro d V A h
    have w : P'.site s.q ∘ atOne v d h = P'.loc (s.slot d) := by
      funext p
      have m : s.slot d ∈ A.slots := h.symm ▸ Finset.mem_singleton_self _
      rw [Province.loc_mem _ _ m]
      exact (cast_site P' (v.at_slot d) _).symm
    exact congrArg (Spark.reg a.shot.series V a.shot.T (H.ore S) A) (funext fun _ => w.symm)

lemma labels_province (d) (P' : Province l) {A : Badges} (h : A.slots = {s.slot d}) (V) :
    Floor.Relabel (P'.site s.q) (((a.floor H v e lit g k).raw d).wallet V A)
      ((a.shot.booklet H (P'.legend y (s.slot d))).wallet V A) := by
  rw [eye_raw.reg d V h]
  exact (eye_province (v := v) P').reg d V h

lemma eye_uni : a.Eye H v (a.floor H v e lit g k).uni (fun _ => e.P.site s.q) e.loc :=
  eye_province e.P

lemma labels (d) {A : Badges} (h : A.slots = {s.slot d}) (V) :
    Floor.Relabel (e.P.site s.q) (((a.floor H v e lit g k).raw d).wallet V A)
      (((a.floor H v e lit g k).uni d).wallet V A) :=
  labels_province d _ h V

lemma reg_Z (V) {A : Badges} (h : A.slots = s.slots) :
    (a.floor H v e lit g k).Z.wallet V A =
    Spark.reg a.shot.series V a.shot.T (H.ore S) A (fun _ => v.both h) :=
  a.reg H v.both V h

end Still
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
