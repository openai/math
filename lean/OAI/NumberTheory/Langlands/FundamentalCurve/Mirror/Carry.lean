module

public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tape.Sampler
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mosaic

/-! Transport of tape samples. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


open Spindle

variable {C D : Ac.{0}} [Abel C] [Abel D] {I : Type} {X B : C} {Y : D} {F : AF C D}

namespace Tape

/-- Transfer of a tape's full word family into another tape. -/
def Carry (S : Tape I X) (T : Tape I Y) (F : AF C D) (v : Mor (F X) Y) :=
  T.has (fun i => F.map (S.val i) ≫ₐ v)

variable {S : Tape I X} {T : Tape I Y} {v : Mor (F X) Y}

lemma Carry.has (h : S.Carry T F v) {f : I → Mor B X} (hf : S.has f) :
    T.has (fun i => F.map (f i) ≫ₐ v) := by
  obtain ⟨m,rfl⟩ := hf.lift
  simpa using Tape.has.comp h (F.map m)

lemma Weave.carry {J : Type*} {w : J → I → Mor B X} (h : S.Weave w)
    (hw : ∀ j, T.has (fun i => F.map (w j i) ≫ₐ v)) :
    S.Carry T F v := by
  obtain ⟨K,_,b,a,ha⟩ := h.all
  rw [Carry]
  simpa [ha,Mor.sum_seq] using has_sum (s:=Finset.univ)
    (fun k _ => (hw (b k)).comp (F.map (a k)))

lemma Carry.after {Z : D} {U : Tape I Z} (h : S.Carry T F v)
    {w : Mor Y Z} (hw : T.routes U id (fun _ => w)) : S.Carry U F (v ≫ₐ w) := by
  simpa [Carry] using hw.has h

lemma Carry.sample_le {J : Type} [Fintype J] {B : C} {A : D} (h : S.Carry T F v)
    (he : F.Exact) (p : Pack X B J) (q : Pack Y A J)
    (z : Mor (F B) A) (hz : ∀ j, z ≫ₐ q.proj j = F.map (p.proj j) ≫ₐ v) (s : J → I) :
    z.push (F.sub (S.sample p s)) ≤ T.sample q s := by
  rw [sample,he.sub_range,← Mor.range_seq]
  rintro _ ⟨y,rfl⟩
  refine (mem_sample ..).mpr ⟨_,h y,fun j => ?_⟩
  rw [← Mor.seq_apply,Mor.seq_assoc,hz,← Mor.seq_assoc,← F.map_seq,scan_proj]

end Tape


variable [Space C] [Space D] {L : Type} [AddCommGroup L] [Phases]
variable [Division] [TorsionData] [UnaryLaws]

lemma Tile.carry (t : Tile L X) (hf : Linear F) (x d u) :
    (t.roll x d u).Carry ((t.map F hf).roll x d u) F (aid _) := by
  apply t.weave.carry
  intro w
  simp only [Mor.seq_aid]
  convert (t.map F hf).weave.ok w using 2
  erw [Tile.act_def,Tile.act_def]
  unfold Tile.move
  exact (t.grid.map_move ..).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
