module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Scores
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.AmpPack
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Stock
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Simultaneous room after a neutral spectator
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
variable {X Y : L.Spool}
@[expose] public section

/-- A spectator admitting strict compression of A to target tag X. -/
def Room (Z : L.Spool) (A : L.H.Bundle) (X : L.Spool) : Prop :=
  ∃ i, (A.tensor Z.h).StrictIso (X.h.tensor Z.h) i

/-- Target unspecified. -/
def Roomy (Z : L.Spool) (A : L.H.Bundle) : Prop :=
  ∃ X : L.Spool, Room Z A X

end
variable {A : L.H.Bundle} {Z Z' : L.Spool}

omit [SecondCountableTopology T.K] in
public lemma Room.tensor (h : Room Z A X) (Y : L.Spool) : Room (Z.tensor Y) A X := by
  obtain ⟨_,hi⟩ := h
  exact ⟨_,(A.strictIso_tAssoc Z.h Y.h).symm.trans
    ((hi.tensor Y.h.strictIso_refl).trans (X.h.strictIso_tAssoc Z.h Y.h))⟩

omit [SecondCountableTopology T.K] in
public lemma Roomy.tensor (h : Roomy Z A) (Y : L.Spool) : Roomy (Z.tensor Y) A :=
  let ⟨_,h⟩ := h
  ⟨_,h.tensor Y⟩

variable [L.CoreScores]

lemma strict_packed {e : IsoA Z.tag Z'.tag} (h : L.wires.score.Clear e.hom) :
    ∃ i, Z.h.StrictIso Z'.h i := by
  have k := L.wires.clear_inv h
  have a := Z.send_recv Z' h.rat
  have b := Z'.send_recv Z k.rat
  let i : IsoA Z.gen Z'.gen := ⟨Z.recv Z' e.hom,Z'.recv Z e.inv,
    Z.send_injective Z (by rw [Z.send_seq, a,b,e.hom_inv,Z.send_aid]),
    Z'.send_injective Z' (by rw [Z'.send_seq, a,b,e.inv_hom,Z'.send_aid])⟩
  refine ⟨i, (Z.strict_send Z' _).mp ?_,(Z'.strict_send Z _).mp ?_⟩
  · change L.wires.Strict (Z.send Z' (Z.recv Z' e.hom))
    rw [a]; exact h.strict
  · change L.wires.Strict (Z'.send Z (Z'.recv Z e.inv))
    rw [b]; exact k.strict

lemma Room.packed (h : Room Z A X)
    {e : IsoA Z.tag Z'.tag} (he : L.wires.score.Clear e.hom) : Room Z' A X := by
  obtain ⟨_,i⟩ := strict_packed he
  obtain ⟨_,h⟩ := h
  exact ⟨_, (A.strictIso_refl.tensor i.symm).trans (h.trans (X.h.strictIso_refl.tensor i))⟩

variable [L.Stock]
omit [L.CoreScores] [SecondCountableTopology T.K] in
lemma spool_mass (L : T.Level) [L.Stock] (r : ℝ) (hr : 0 ≤ r) :
    ∃ Z : L.Spool, Z.h.rank = r :=
  let ⟨Z,h⟩ := Stock.any_rank (L := L) r hr
  ⟨.hard L Z,h⟩

omit [L.CoreScores] [SecondCountableTopology T.K] in
lemma room_one (hr : A.rank = X.h.rank) :
    ∃ Z : L.Spool, Z.Pos ∧ Room Z A X := by
  obtain ⟨Z,hz,_,h⟩ := Stock.fit_wire A X.tag
    (hr.trans (L.H.rank_iso (L.H.gen.iso X.link)))
  let Y := Spool.hard L Z
  exact ⟨Y,lt_of_lt_of_eq zero_lt_one hz.symm,_,
    h.trans (Bundle.strictIso_mapIso _ _ (L.H.obj.iso (X.tensor Y).link)).symm⟩

variable [L.wires.AmpPack] {ι : Type} [Countable ι]

public theorem room_many [Nonempty ι] (A : ι → L.H.Bundle) (X : ι → L.Spool)
    (hr : ∀ i, (A i).rank = (X i).h.rank) :
    ∃ Z : L.Spool, Z.h.rank = 1 ∧ ∀ i, Room Z (A i) (X i) := by
  choose Z hz r using fun i => room_one (hr i)
  obtain ⟨n,hn⟩ := exists_surjective_nat ι
  obtain ⟨U,hu,k⟩ := Wires.amp_pack (W := L.wires) (fun i => (Z (n i)).tag)
    (fun i => by rw [Spool.size_tag]; exact hz _)
  let Y := Spool.hard L U
  have hy : 0 < Y.h.rank := hu.trans_eq Y.size_tag
  obtain ⟨V,hv⟩ := spool_mass L _ (inv_nonneg.mpr hy.le)
  refine ⟨Y.tensor V,(L.H.rank_tensor _ _).trans ?_,?_⟩
  · change Y.h.rank * V.h.rank = _
    rw [hv,mul_inv_cancel₀ hy.ne']
  · intro i
    obtain ⟨i,rfl⟩ := hn i
    obtain ⟨J,-,_,h⟩ := k i
    exact (((r _).tensor (.hard L J)).packed (Z' := Y) h).tensor V

/-- One prescribed target plus countably many compressible bundles. -/
public theorem room_main (hr : A.rank = X.h.rank) (G : ι → L.H.Bundle) :
    ∃ Z : L.Spool, Z.h.rank = 1 ∧ Room Z A X ∧ ∀ i, Roomy Z (G i) := by
  choose Y hy using fun i => spool_mass L (G i).rank (L.H.rank_nonneg _)
  obtain ⟨Z,hz,h⟩ := room_many (fun i : Option ι => i.elim A G)
    (fun i => i.elim X Y) (by rintro (_|i); exact hr; exact (hy i).symm)
  exact ⟨Z,hz,h none,fun i => ⟨_,h (some i)⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
