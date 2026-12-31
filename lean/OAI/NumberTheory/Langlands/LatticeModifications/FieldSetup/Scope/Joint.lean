module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portrait
public import OAI.NumberTheory.Langlands.LatticeModifications.Tally
public import OAI.NumberTheory.Langlands.Imprint
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.Plaque.Geo.OK.Fare
import OAI.NumberTheory.Langlands.Plaque.GeoPi

/-!
# Joint fare trace
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open MGL _root_.MeasureTheory MulOpposite
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p) {Ω : Set (Offset S.n F)} (h : Ω.Nonempty)
  (k : Jordan (Offset.Haar S.n F S.b))

local notation "D" => (Unit → AutoSpace S.n F)
local notation "G" => l.geometry.pi Unit
local notation "X" => Wall.Setting.Stone (l.imprint h)

public abbrev inscribe : l.Imprint Ω → X :=
  letI := (l.imprint h).action
  (l.imprint h).plaques.diagram

local notation "diag" => l.inscribe h

def Counts (m : Tally X) : Prop :=
  ∀ s, m.mass s = l.fare k (diag ⁻¹' s)

open Classical in
public def fareTrace : (l.imprint h).Trace :=
  if e : ∃ m, Counts l h k m then e.choose.integrate else 0

variable [HaveLocale]

lemma ticket {s : Set X} (hs : IsClopen s) :
    letI := l.action; letI := Plaque.piAction l.J (AutoSpace S.n F) Unit
    (G).Ticket (diag ⁻¹' s) := by
  let := l.action
  let := Plaque.piAction l.J (AutoSpace S.n F) Unit
  apply (((l.geometry_OK.pi Unit).goodTracks ?_).large _).mp
  · exact (l.imprint h).plaques.diagram_preimage_mem hs
  · obtain ⟨v,hv⟩ := h
    exact ⟨fun _ => v,hv⟩

variable {k}

lemma counter (hk : (k : Set _) ⊆ Ω) :
    ∃ m, Counts l h k m ∧ l.fareTrace h k = m.integrate := by
  let := l.action
  let := Plaque.piAction l.J (AutoSpace S.n F) Unit
  have e : ∃ m, Counts l h k m := by
    exact ⟨{
      mass := _
      add := fun _ ht d => (l.geometry_OK.pi Unit).fare_union
        (fun _ hu => hk hu) (l.ticket h ht) (d.preimage _)
    }, fun _ => rfl⟩
  rw [fareTrace,dite_eq_left e]
  exact ⟨_,e.choose_spec,rfl⟩

public lemma fareTrace_balanced (hk : (k : Set _) ⊆ Ω) :
    (l.imprint h).Balanced (l.fareTrace h k) := by
  let := l.action
  let := Plaque.piAction l.J (AutoSpace S.n F) Unit
  obtain ⟨m,em,e⟩ := l.counter h hk
  rw [e]
  refine ⟨m.nonneg ?_, fun f g j => m.invariant _ (MulAction.surjective _) ?_ f g⟩
  · intro s _
    rw [em]
    exact measureReal_nonneg
  intro s hs
  rw [em,em]
  refine Eq.trans ?_ ((l.geometry_OK.pi Unit).fare_trans (k := k.functionUnit)
    (fun _ hu => hk hu) (l.ticket h hs) j)
  apply congrArg
  ext d
  change op j • diag d ∈ s ↔ diag (op j • d) ∈ s
  rw [show diag (op j • d) = _ from (l.imprint h).plaques.diagram_smul d (op j)]

public lemma fareTrace_indicator (hk : (k : Set _) ⊆ Ω)
    (f : LocallyConstant X ℝ) (s : Set X)
    (e : ∀ x, f x = s.indicator (fun _ => 1) x) :
    l.fareTrace h k f = l.fare k (diag ⁻¹' s) := by
  obtain ⟨m,em,hm⟩ := l.counter h hk
  rw [hm, m.indicator f s e, em]

public lemma fareTrace_total (hk : (k : Set _) ⊆ Ω) :
    l.fareTrace h k 1 = (Offset.Haar S.n F S.b).real k := by
  let := l.action
  let := Plaque.piAction l.J (AutoSpace S.n F) Unit
  rw [l.fareTrace_indicator h hk _ Set.univ (by simp)]
  exact ((l.geometry_OK.pi Unit).fare_total (fun _ hu => hk hu)).trans k.mass_functionUnit

public lemma fareTrace_apply (hk : (k : Set _) ⊆ Ω) (f : LocallyConstant X ℝ) :
    l.fareTrace h k f = ∑ a ∈ f.range_finite.toFinset,
      a * l.fare k (diag ⁻¹' (f ⁻¹' {a})) := by
  obtain ⟨m,em,e⟩ := l.counter h hk
  rw [e,m.integrate_apply]
  exact Finset.sum_congr rfl (fun _ _ => congrArg _ (em _))

public lemma imprint_portrait (p0 : (l.setting Unit).Portrait) :
    (l.imprint h).Portrait := by
  let := l.action
  let := Plaque.piAction l.J (AutoSpace S.n F) Unit
  intro K hK O ho hz
  obtain ⟨n,s,hs,d,e⟩ := p0 _ hK _ ho hz
  let f : l.Imprint Ω → D := Plaque.Geo.Track.leg false
  refine ⟨n,fun i => f ⁻¹' s i, fun i => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (l.geometry_OK.pi Unit).track_leg_large
      ⟨fun _ => h.some,h.some_mem⟩ false (hs i).1
  · exact fun j hj => congrArg (f ⁻¹' ·) ((hs i).2.1 j hj)
  · exact fun j hj => ((hs i).2.2 j hj).preimage f
  · exact fun _ _ ne => (d ne).preimage f
  · rw [← Set.preimage_iUnion,e,Set.preimage_univ]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
