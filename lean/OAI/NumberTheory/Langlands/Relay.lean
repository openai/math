module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SepAPI
public import OAI.NumberTheory.Langlands.Base.TransportAPI
public import OAI.NumberTheory.Langlands.OC.BaseAPI
public import OAI.NumberTheory.Langlands.OCTransport

import OAI.NumberTheory.Langlands.Choices
import OAI.NumberTheory.Langlands.Base.Good
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith
open Cardinal

private def raw (C : Ac.{0}) : Cardinal := max #(C.Obj) (#((X : C) × (Y : C) × Mor X Y))

private theorem size_raw {C : Ac} {κ} (h : raw C ≤ κ) : C.SizeLE κ where
  obj := (le_max_left ..).trans h
  mor X Y := by
    refine le_trans ?_ ((le_max_right ..).trans h)
    exact mk_le_of_injective (f := fun f => ⟨X,Y,f⟩) (by intro a b e; simpa using e)

theorem ArithmeticIntersections.Arith.exists_extension [ExistsECAPI] (R : Arith) [Full R] [Trimmed R] :
    ∃ (S : Arith) (Λ : Cardinal), S.EC Λ ∧ ∃ m : Map R S, m.Strong := by
  obtain ⟨Λ,h,l⟩ := exists_largeCard_ge (max (raw R.C) (raw R.G))
  obtain ⟨S,hS,m⟩ := ExistsECAPI.exists_EC R Λ l
    ⟨size_raw ((le_max_left ..).trans h), size_raw ((le_max_right ..).trans h)⟩
  exact ⟨S,Λ,hS,m⟩

namespace Base

variable {I : Type} {U : UFrame I}


/-- Any passage has a lift to designations if source weights are prescribed. -/
theorem exists_relay [PlaceBridgeAPI] (A : I → Base) [∀ i, (A i).Regular]
    {S : Arith} (p : Passage U (fun i => (A i).R) S) :
    ∃ pl sc, ∃ r : Relay U A ⟨S,pl,sc⟩, r.p = p := by
  have h (F : LField) (w : Place F) :
      ∃ v : S.Place, Nonempty (PlaceBridge p (fun i => (A i).place F w) v) :=
    PlaceBridgeAPI.paired p _ w.weight_pos
      (by simp only [Regular.weight]; exact tendsto_const_nhds)
  choose pl hp using h
  exact ⟨pl, fun x => p.unit.mor p.unit (fun i => (A i).scalar x),
     ⟨p, fun F w => (hp F w).some, fun _ => rfl⟩, rfl⟩

variable [SeparationTransport] [OC.BaseAPI] [OC.Transport] {D : ℝ → ℕ}

theorem good_push {A : Base} [Coherent A.R] (ha : A.Ordinary) (hs : A.R.SeparatesAbove D)
    {S : Arith} {Λ} (h : S.EC Λ) {m : Map A.R S} (hm : m.Strong) :
    (A.push m).Good D := by
  have := h.full
  exact good (OC.BaseAPI.regular (ha.push hm)) h (hs.along hm) (ha.push hm)

theorem good_relay [U.CI] {A : I → Base} (ha : ∀ i, (A i).Ordinary)
    (hs : ∀ i, (A i).R.SeparatesAbove D) {B : Base} (r : Relay U A B)
    {Λ} (h : B.R.EC Λ) : B.Good D :=
  good (OC.BaseAPI.regular (r.ordinary ha)) h (r.p.separatesAbove hs) (r.ordinary ha)

variable [ExistsECAPI]

theorem exists_ec_of (A : Base) [Full A.R] [Trimmed A.R]
    (ha : A.Ordinary) (hs : A.R.SeparatesAbove D) :
    ∃ B : Base, B.Good D ∧ ∃ m : Map A.R B.R, m.Strong ∧ A.Preserves B m := by
  obtain ⟨_,_,h,m,hm⟩ := A.R.exists_extension
  exact ⟨_, good_push ha hs h hm, m, hm, A.preserves_push m⟩

variable [LimitsAPI] [PlaceBridgeAPI]

theorem exists_ec_of_ul (U : UFrame I) [U.CI] (A : I → Base)
    [∀ i, Compatible (A i).R] (ha : ∀ i, (A i).Ordinary)
    (hs : ∀ i, (A i).R.SeparatesAbove D) :
    ∃ B : Base, B.Good D ∧ ∃ r : Relay U A B, r.p.T.IsDense := by
  obtain ⟨T,_,_,l,_,_,_⟩ := LimitsAPI.trim U (fun i => (A i).R)
  obtain ⟨S,_,h,m,hm⟩ := T.exists_extension
  have := h.full
  have : ∀ i, (A i).Regular := fun i => OC.BaseAPI.regular (ha i)
  obtain ⟨_,_,r,eq⟩ := exists_relay A (l.passAlong m hm (reg_of_coherent S))
  exact ⟨_, good_relay ha hs r h, r, eq.symm ▸ (inferInstance : IsDense T)⟩

private theorem relayAux (U : UFrame I) [U.CI] (A : I → Base) (h : ∀ i, (A i).Good D) :
    ∃ B : Base, B.Good D ∧ ∃ r : Relay U A B, r.p.T.IsDense := by
  have : ∀ i, (A i).Valid := fun i => (h i).valid
  exact exists_ec_of_ul U A (fun i => (A i).ordinary) (fun i => (h i).separatesAbove)

theorem haveRelay_of : HaveRelay where
  exists_good U _ A _ h := by
    obtain ⟨_,k,r,_⟩ := relayAux U A h
    exact ⟨_,k,⟨r⟩⟩
  dense_exists_good U _ A _ h := relayAux U A h

end Base
end OAI.NumberTheory.Langlands
