module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Watch.Stellar.DuskStellar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alias
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Parlor
public import OAI.NumberTheory.Langlands.FundamentalCurve.StabCompat
import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Twirl

/-!
# Floor for alias forecasts

A valid visitor can be seated in the crowd allowing aliases. Use the
*original* sample and twist its recording; the visitor's compatibility
of field embeddings supplies the coefficient compatibility
required for the alias forecast theorem.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open CategoryTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup Dusk Twirl

section
open Cyc
open scoped Ac
variable {N : Ac.{0}} [Tensor N]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}]
variable {R S : WireSys N} {F : TFun N (FB C)} {p : ℕ} [Fact p.Prime]

lemma preFilm_refrain (f : Film p S F) (e : R.Emb S) {U g} (h : f.Refrain U g) :
    (preFilm f e).Refrain U g := by
  intro _ hs ho _ hd _ y
  exact h hs ho hd (e y)
end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable {W : Palace S} {T : Tower W.B}
variable [T.ProductLaws] [LevelPolicy T.K] [HasPicard T.K]

/-- To view Dusk data as an instance of Dulcimer. -/
abbrev outfit (S : FieldSetup F) : Dulcimer.Shell (config S) where
  Leg := S.Leg
  aux := S.aux
  tilt := S.tilt
  eyes := S.eyes

abbrev floorSet (W : Palace S) (T : Tower W.B)
    [T.ProductLaws] [LevelPolicy T.K] [HasPicard T.K] : Set (pit W T).Mic :=
  Dulcimer.crowdK T W.f (config S) (outfit S) (ban S)

section

variable (d : Entry W T) {k : T.K} (t : Twist d.donor (1,k))

abbrev twirled : Entry W T :=
  ⟨t.donor,d.opens,d.strong⟩

def Reads : Prop :=
  ∀ x, (twirled d t).l.τ ((GalCompact.artin T.K S.split k) x) = d.l.τ x

/-- Starting with a seated sample, obtain a compatible aliased
microphone in the forecast display, with the scope of the new donor. -/
lemma seated_floor [(W.B.prime d.donor.p).Central] (ht : Reads d t)
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)] [Subsingleton (Eval C)]
    {s : SkySample (W.B.prime d.donor.p) C}
    {V : TFun W.B.R.N (FB C)}
    {v : Vocal (W.f.rep.seq V.core) d.o.geo} {g : Take d.donor V}
    (hs : Seated W.toVestibule T d.donor s V v g) :
    { d.mic v g with
      scope := (twirled d t).l
      r := recording (1,k) (g.r (level W T) d.small) } ∈ floorSet W T := by
  cases hs with
  | mk x g hc =>
    let : (W.B.prime t.donor.p).Central :=
      inferInstanceAs ((W.B.prime d.donor.p).Central)
    refine Dulcimer.InvitedK.mk t.donor d.eligible d.opens d.eligible
      x.sample ?_ _ (t.plays (g.plays _ d.small))
    refine ⟨hc.actual, ⟨k, d.l.v, g.still, rfl, ?_, hc.portrait, rfl⟩, t.chorus hc.chorus, ?_⟩
    · intro y
      change (twirled d t).l.τ y = d.l.τ ((GalCompact.artin T.K S.split k)⁻¹ y)
      exact (congrArg (twirled d t).l.τ
        (AlgEquiv.apply_symm_apply (GalCompact.artin T.K S.split k) y)).symm.trans (ht _)
    · obtain ⟨mix,hc,hv,hr⟩ := hc.mixed
      refine ⟨mix,hc,hv,?_⟩
      intro _ _ hw
      exact preFilm_refrain _ t.relabel (hr hw)

end

variable [VelocityKit.{0}] [W.Excellent] [T.Valid]

lemma floor_multi [Dulcimer.AliasLaw] (a : Watch W T) (h : a.Stellar) :
    (pit W T).Multitalented (floorSet W T) (gal W T).H := by
  have := h.picard
  have := h.absorption
  have := h.second
  have := h.scope
  have := h.authentic
  have := h.hushing
  exact Dulcimer.AliasLaw.multitalented T (config S) (outfit S) h.reaches
    W.headliner Finset.Subset.rfl

public lemma supply_parlor [HaveStabCompat] [Dulcimer.AliasLaw]
    (a : Watch W T) (h : a.Stellar) :
    Parlor a Visitor.Valid := by
  refine ⟨floorSet W T, floor_multi a h, fun v hv => ?_⟩
  -- For this valid visitor rotate the recording and evaluation.
  refine ⟨recording v.z ((a.sheet v.d.donor).r (level W T) v.d.small),
    ⟨rfl, fun _ => rfl⟩, ?_⟩
  obtain ⟨t⟩ := nonempty_twist v.d.donor v.z
  -- Identify the visitor's scope with that of the rotated donor.
  have ep : v.l.v = (twirled v.d t).l.v :=
    Subtype.ext (hv.place.trans (t.sector S.split).symm)
  have eq : v.l = (twirled v.d t).l :=
    FieldSetup.Scope.ext ep (hv.cast.trans (congrArg (W.P.cast S.split) ep))
  have ht : Reads v.d t := fun x =>
    (congrArg (fun l => FieldSetup.Scope.τ l (v.σ x)) eq).symm.trans (hv.reads x)
  unfold Visitor.mic
  rw [eq]
  -- Original donor has a seated sample, as needed for seated_floor.
  obtain ⟨_, _, ha⟩ := h.aligned
  let := W.center v.d.donor.p
  exact seated_floor v.d t ht (ha v.d.donor).2

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
