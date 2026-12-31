module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip.Slide
import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip.Slidable.SlideJoin
import OAI.NumberTheory.Langlands.LatticeModifications.RattleActual
import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip.JointsFramed
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Model
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Actual
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.CornerFrames
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Nonassoc

/-!
# P4 exchange:theorem (1): exchange on marked chains and arcs
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip

open Exchange Slip

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K]
  {A B D : Slip K}
  {p : ℕ} [Fact p.Prime] [CharP K p] {n : ℕ} {E : Type}
  {P : Profile n E} (π : Equiv.Perm E) (t : P.Tip)
  (c : P.Panel → Tag p K) (d : t.dst.Panel → Tag p K)
  {L : ℝ}
variable {π t c d}

namespace Slidable

lemma unassoc (r : t.Slidable c d L) (a) (h : t.info = some a) :
    ¬ Associated (c (.inl (t.fst h))).α (c (.inl (t.snd h))).α := by
  obtain ⟨T,hT,-⟩ := r.cross a h
  exact hT.separates.not_assoc

local notation "X" => Tags.String (Tags.ofTag P π c)
local notation "Y" => Tags.String (Tags.ofTag (dst t) π d)

lemma exchanges (r : t.Slidable c d L) (x : X) : ∃! y : Y, t.Tied x y := by
  obtain ⟨y,h⟩ := exists_tied r.tag r.unassoc x
  exact ⟨y,h,fun _ k => tied_unique r.tag r.unassoc k h⟩

lemma slides (r : t.Slidable c d L) : t.Slides π c d L where
  exchanges := r.exchanges
  arcs _ _ _ := by
    apply r.arcs_of_join modelKit.solve _ r.exchanges
    intro B x y J
    have eq (k) : (B.tags π c).z k = (B.tags π d).z (t.panel k) :=
      congrArg (fun u => (B.tag u).z) (r.tag k)
    obtain ⟨z,rfl,e⟩ := J.framed eq rfl
    exact ⟨z,J.tied eq rfl e⟩
  depth h _ hs _ _ _ _ e f h0 h1 := by
    obtain ⟨T,hT,rfl⟩ := r.cross _ h
    obtain ⟨e0,e1⟩ := e.span h r.tag
    obtain ⟨f0,f1⟩ := f.span h r.tag
    exact actualKit.corner hT.separates.symm (reverse e0) e1 (reverse f0) f1 hs h0 h1

variable (π) in
/-- Exchange of adjacent elementary steps: correspondence,
identification of arcs, depth estimate in both directions. -/
public theorem correspond (r : t.Slidable c d L) : t.Correspond π c d L :=
  ⟨r.slides,r.symm.slides⟩

end Slidable
end OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip
