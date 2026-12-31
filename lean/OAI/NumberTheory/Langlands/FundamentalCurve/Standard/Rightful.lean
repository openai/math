module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.DeletionAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Native

/-! Stamp Rightful. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Forms Sites Shape

variable {k : Type} [Field k]
variable (P : Pseudo k Timed)

/-- Intrinsic prime label of an invariant closed locus from the time action. -/
def Beacon (p : Nat.Primes) (U : (P.obj whole).Patch) : Prop :=
  Minimal P U ∧ ∃ V, U ≤ V ∧ IsCoatom V ∧
    ∀ t, V.restrict (P.map (timeArrow whole t)) = V ↔
      t.toAdd ∈ AddSubgroup.zmultiples (Real.log p.val)

open Classical in
/-- Canonical retained marking at the complete set of primes. -/
def beacon (p : Nat.Primes) : (P.obj whole).Patch :=
  if h : ∃ U, Beacon P p U then h.choose else ⊤

def rightMarks (S : Cof) (e : ℕ ≃ S.val) : Markings (P.obj ⟨right S⟩) :=
  fun i => (beacon P (e i)).restrict (P.map (forgetPrimes S))

structure Rightful (U : Deco.Family P.total) : Prop where
  native (S e) : U.restrict (P.incl ⟨right S⟩) = (rightMarks P S e).native True
  principal (S e) : (rightMarks P S e).Principal


private theorem prime_eq {p q : Nat.Primes}
    (e : AddSubgroup.zmultiples (Real.log p.val) = AddSubgroup.zmultiples (Real.log q.val)) :
    p = q := by
  have h (p : Nat.Primes) : (1:ℝ) < p.val := by exact_mod_cast p.2.one_lt
  have h' (p : Nat.Primes) : (p.val:ℝ) ∈ Set.Ioi 0 := zero_lt_one.trans (h p)
  have hp := Real.log_pos (h p)
  have hq := Real.log_pos (h q)
  rw [AddSubgroup.zmultiples_eq_zmultiples_iff] at e
  · rcases e with a|a
    · exact Subtype.ext (Nat.cast_injective (Real.log_injOn_pos (h' p) (h' q) a))
    · exact ((neg_neg_of_pos hp).trans hq).ne a |>.elim
  · exact fun hi => hp.ne' hi.eq_zero'

variable {P}

theorem Beacon.eq_iff (d : Deletion P) (p) (U) :
    Beacon P p U ↔ U = beacon P p := by
  obtain ⟨V, -, m, single, period, -⟩ := d
  obtain ⟨W,l,c⟩ := single p
  have h : Beacon P p (V p) :=
    ⟨(m _).mpr ⟨_,rfl⟩, W,l,c,period p W l c⟩
  have k : Beacon P p (beacon P p) := by
    rw [beacon,dite_eq_left (show ∃ U, Beacon P p U from ⟨_,h⟩)]
    exact Classical.choose_spec _
  have e (X) : Beacon P p X → X = V p := by
    rintro ⟨b,Y,t,s,r⟩
    obtain ⟨q,rfl⟩ := (m _).mp b
    exact congrArg V (prime_eq (SetLike.ext fun t' =>
      (period q Y t s (Multiplicative.ofAdd t')).symm.trans (r _)))
  exact ⟨fun b => (e U b).trans (e _ k).symm, fun e => e.symm ▸ k⟩

theorem Deletion.beacon (d : Deletion P) (p) : Beacon P p (beacon P p) :=
  (Beacon.eq_iff d ..).mpr rfl

def Cof.enumerate (S : Cof) : ℕ ≃ S.val :=
  have : Infinite S.val := by
    rw [Set.infinite_coe_iff, ← compl_compl S.val]
    exact S.property.infinite_compl
  letI := Encodable.ofCountable S.val
  letI := Denumerable.ofEncodableOfInfinite S.val
  (Denumerable.eqv S.val).symm

theorem Rightful.exact {U : Deco.Family P.total} (h : Rightful P U)
    (S) : (U.restrict (P.incl ⟨right S⟩)).Exact := by
  rw [h.native S S.enumerate]
  exact (h.principal S S.enumerate).exact _


end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
