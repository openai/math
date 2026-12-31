module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Drum
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Tuning
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-! # Bounded drum and conductor extraction -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open DG Supply Emission PIT

noncomputable section

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
  {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]
variable {h : Perch x U F G m}
variable {M : Type} [GeneralizedBooleanAlgebra M] {t : Trolley h M}

omit [Serre.Available.{0}] in
private lemma grown_unit {N : Machine I} (H : Hedge N) : H.Grown 1 := by
  refine ⟨Usage.empty, ?_, 1, .of_forall fun i => (N.bench i).rank_unit.le⟩
  change Approaches _ _ (fun _ => Tokens.width ∅) 0
  rw [Tokens.width_empty]
  exact Approaches.const (Face.supports_zero _)

variable {q : h.tY.Packet}

omit [GeneralizedBooleanAlgebra M] in
lemma tight (hh : ∀ v, t.HereX v q) : Tight t q := by
  let v : h.seed := ⟨1, grown_unit _⟩
  obtain ⟨c, k⟩ := (hh v).bound
  refine ⟨c, k.mono fun i a => ?_⟩
  open scoped Ac in
    change (x i).bench.rank (tUnit _ ⊗ₒ (x.machine m).value (t.wy q) i) ≤ c at a
  rw [Bench.rank_tensor, Bench.rank_unit, one_mul] at a
  exact a

lemma rent_tight (r : t.Rented) (hq : t.HotY q) : Tight t q :=
  tight fun v => by
    obtain ⟨_, ⟨l⟩⟩ := r.X v q hq
    exact l.here

variable {a : h.Hull M} (p : t.Voucher a) (hq : t.HotY q)

include p hq in
lemma voucher_tight : Tight t q := tight fun v => (p.X v q hq).here

def fromVoucher :
    Conduct t q (h.run ⋙ (a.T q).src.h) where
  here v := (p.X v q hq).here
  iso v := (p.X v q hq).iso
  move := p.moveX hq


end

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
