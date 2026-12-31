module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PatchRadio
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeScene
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch
import OAI.NumberTheory.Langlands.GeoOne

/-!
# A footprint at a residual coast

The full plaque of the footprint is obtained by saturating by the
stabilizer and blurring. Area is exactly label mass over stabilizer
volume when unambiguous.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Drift

open Topology.Langlands

open FieldSetup Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

open _root_.MeasureTheory Plaque MulOpposite

variable {B : Shape (l.roster Unit)} (y : B.Coast)

def stab : Subgroup l.J := l.ground.radioStab (y ())

lemma stab_isCO : IsCO (stab y) := l.ground.radioStab_isCO _

def Reads (f : l.geometry.Foot) : Prop :=
  letI := l.action
  f.Reads (stab y)

def print (f : l.geometry.Foot) : Set (l.setting Unit).D :=
  letI := l.action
  {lab | lab () ∈ f.tube (stab y)}

variable [HaveLocale]

lemma print_small (f : l.geometry.Foot) :
    letI := (l.setting Unit).action
    print y f ∈ (l.setting Unit).plaques.small := by
  let := (l.setting Unit).action
  let := l.action
  apply l.geometry_OK.one_small.mpr
  exact (l.geometry_OK.matches.small _).mpr (l.geometry_OK.small_tube (stab_isCO y) f)


lemma print_large (f : l.geometry.Foot) :
    letI := (l.setting Unit).action
    print y f ∈ (l.setting Unit).plaques.large :=
  letI := (l.setting Unit).action
  (l.setting Unit).plaques.sub (print_small y f)

lemma print_fixed (f : l.geometry.Foot) :
    letI := (l.setting Unit).action
    Plaques.Fixed y.stab (print y f) := by
  let := l.action
  intro j hj
  exact Set.ext fun lab => Set.ext_iff.mp
    (l.geometry_OK.fixed_tube f (stab y) _ (hj ())) (lab ())

lemma stab_vol :
    (l.roster Unit).Haar.real y.stab = l.geometry.vol.real (stab y) := by
  let := l.action
  let := l.geometry_OK.vol_isHaarMeasure
  let k (_ : Unit) := (stab y : Set l.J)
  have e : (y.stab : Set ((l.roster Unit).JAll)) = Set.univ.pi k :=
    Set.ext fun j => ⟨fun h i _ => h i, fun h i => h i (Set.mem_univ i)⟩
  rw [e]
  change (Measure.pi (fun _ => l.geometry.vol)).real _ = _
  simp [Measure.real, Measure.pi_pi, k]

lemma stab_vol_pos : 0 < (l.roster Unit).Haar.real y.stab := by
  rw [stab_vol]
  let := l.action
  exact l.geometry_OK.vol_pos (stab_isCO y)

lemma print_mass {f : l.geometry.Foot} (h : Reads y f) :
    letI := (l.setting Unit).action
    (l.setting Unit).plaques.μ (print y f) =
      f.area * (l.roster Unit).Haar.real y.stab := by
  let := l.action
  rw [stab_vol]
  exact (l.geometry_OK.one_mass (f.tube (stab y))).trans
    ((l.geometry_OK.matches.μ _).trans (l.geometry_OK.tube_eq (stab_isCO y) h))

lemma trace_print (f : l.geometry.Foot) {lab} (h : lab () ∈ f.trace) :
    lab ∈ print y f := by
  let := l.action
  exact l.geometry_OK.trace_subset f _ h


abbrev radio := l.field.radio (y ())

omit [HaveLocale] in
lemma radio_fixed {k : l.J} (h : k ∈ stab y) :
    l.field.shift _ k (radio y) = radio y :=
  (l.field.radio_traj ..).symm.trans (congrArg _ h)

/-- Bring both labels and strings back into the reads of a foot.
Caller already entered the printed plaque after change of marking by j. -/
lemma thaw {f : l.geometry.Foot} {t}
    (x : (Tags.ofTag (B.profile ()) l.perm t).String)
    (z : (l.setting Unit).D)
    (j : (l.roster Unit).JAll)
    (hz : letI := (l.setting Unit).action; op j • z ∈ print y f)
    {d} (hx : Tags.String.LinkBox d (l.field.shift _ (j ())⁻¹ x) (radio y)) :
    ∃ w : l.Window, w.1 = 1 ∧ l.view (z ()) w ∈ f.trace ∧
      Tags.String.LinkBox d (l.field.shift _ w.2.1⁻¹ x) (radio y) := by
  let := l.action
  change op (j ()) • z () ∈ f.tube (stab y) at hz
  obtain ⟨⟨g,k,r⟩, ⟨hg,hk,-⟩, e⟩ := hz
  have ok := l.geometry_OK
  refine ⟨(1,j (),1) * (1,k⁻¹,r⁻¹), one_mul _, ⟨g,hg,?_⟩, ?_⟩
  · unfold FieldSetup.Scope.view
    rw [← ok.act, ok.as_smul, ← e, ok.act]
    simp [Prod.mk_mul_mk, ok.as_shift]

  · change Tags.String.LinkBox d (l.field.shift _ (j () * k⁻¹)⁻¹ x) _
    rw [mul_inv_rev, inv_inv, l.field.shift_mul, ← radio_fixed y hk]
    exact ⟨fun i => (hx.lat i).smul (.refl ..), hx.aux⟩

/-- Single-foot corollary. -/
lemma thaw_hit {C : Scene B l.field}
    (b : Basin (l.setting Unit) B)
    {f : l.geometry.Foot}
    (hf : b.U ⊆ print b.y f)
    {x : C.Strings} {z s} (h : b.Hit x z s) :
    ∃ w : l.Window, w.1 = 1 ∧ l.view (z ()) w ∈ f.trace ∧
      Tags.String.LinkBox ((s • b.w) ())
        (l.field.shift _ w.2.1⁻¹ (x ())) (radio b.y) := by
  obtain ⟨j,e,near⟩ := h
  exact thaw _ _ _ j (hf e) ⟨near.lat (),near.aux ()⟩

end Drift

end OAI.NumberTheory.Langlands.LatticeModifications

