module

public import OAI.NumberTheory.Langlands.PP.Abel
public import OAI.NumberTheory.Langlands.CutsRealization
import OAI.NumberTheory.Langlands.RawPP.Moves

/-!
# The graph category realizes the given system
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.PP

open RawPP

variable {C : Ac} (S : PP C) {X Y : C}

theorem dense : S.wire.SubquotDense := by
  intro U
  let A := Node.box U
  let B : S.Box _ := ⟨⊥,A.hi,bot_le⟩
  obtain ⟨p,_,pr⟩ := Box.move (A := B) (B := A) bot_le A.le le_rfl
  obtain ⟨i,ik,_⟩ := Box.move (A := B) (B := S.whole _) le_rfl bot_le le_top
  let V : S.cat := Node.interval B
  exact ⟨Node.base U, Node.interval B, i, p,
    (S.shows (show Mor V (S.wire (Node.base U)) from i)).injective_iff.mpr ik,
    (S.shows (show Mor V U from p)).surjective_iff.mpr pr⟩

theorem wire_act (f : Mor X Y) (x : El (S.wire X)) :
    S.wire.map f x = S.model.act f x := by
  have h : (S.code (S.wire X)).rep x x := rfl
  exact (show S.model.act f x = S.wire.map f x from
    (Box.Respects.whole f).rep_act (F := S.code (S.wire Y)) h).symm

/-- Range as predicate. -/
def rangePred {U : S.cat} (f : Mor U (S.wire X)) : S.pred X :=
  S.ran (S.asGraph f).rel

theorem mem_rangePred {U : S.cat} (f : Mor U (S.wire X)) (x : El (S.wire X)) :
    S.model.mem (S.rangePred f) x ↔ x ∈ f.range :=
  (S.shows f).ran_iff (show (S.code (S.wire X)).rep x x by rfl)

theorem exists_rangePred (p : S.pred X) :
    ∃ (U : S.cat) (f : Mor U (S.wire X)), S.rangePred f = p := by
  let A : S.Box X := ⟨⊥,p,bot_le⟩
  obtain ⟨f,_,fr⟩ := Box.move (A := A) (B := S.whole X) le_rfl bot_le le_top
  exact ⟨Node.interval A,f,fr⟩

/-- Interpret predicates on wires as subobjects in the graph category. -/
def asSub (p : S.pred X) : Sb (S.wire X) :=
  ⟨S.model.mem p, by
    obtain ⟨_,f,rfl⟩ := S.exists_rangePred p
    exact f.range.isSb.congr fun x => (S.mem_rangePred f x).symm⟩

theorem asSub_rangePred {U : S.cat} (f : Mor U (S.wire X)) :
    S.asSub (S.rangePred f) = f.range :=
  Sb.ext (S.mem_rangePred f)

theorem asSub_injective : Function.Injective (S.asSub (X := X)) := by
  intro p q e
  rw [S.eq_iff]
  change ∀ x, x ∈ S.asSub p ↔ x ∈ S.asSub q
  rw [e]
  exact fun _ => Iff.rfl

theorem asSub_surjective : Function.Surjective (S.asSub (X := X)) :=
  fun s => ⟨_,(S.asSub_rangePred _).trans s.range_incl⟩

def cutHom : S.Hom S.wire.pp where
  app := S.asSub
  app_top := Sb.ext fun x => ⟨fun _ => Sb.mem_top x, fun _ => S.model.mem_top x⟩
  app_bot := Sb.ext fun x => S.model.mem_bot x
  app_sup p q := Sb.ext fun x => (S.model.mem_sup p q x).trans
    ⟨fun ⟨y,z,hy,hz,e⟩ => ⟨y,hy,z,hz,e⟩, fun ⟨y,hy,z,hz,e⟩ => ⟨y,z,hy,hz,e⟩⟩
  app_inf p q := Sb.ext fun x => S.model.mem_inf p q x
  app_map f p := Sb.ext fun y => (S.model.mem_map f p y).trans <| by
    change _ ↔ ∃ x ∈ S.asSub p, S.wire.map f x = y
    simp only [S.wire_act]
    rfl
  app_pre f q := Sb.ext fun x => (S.model.mem_pre f q x).trans <| by
    change _ ↔ S.wire.map f x ∈ S.asSub q
    rw [S.wire_act]
    rfl

def realization : S.Realization S.wire where
  dense := S.dense
  hom := S.cutHom
  inj := fun _ => S.asSub_injective
  surj := fun _ => S.asSub_surjective

end OAI.NumberTheory.Langlands.PP
