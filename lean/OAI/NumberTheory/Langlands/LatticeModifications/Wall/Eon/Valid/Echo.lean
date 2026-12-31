module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.GlowAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.PointMarkerAPI.PointLift
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Marks
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.ShineEq
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge.Kin
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ridge

/-!
# Straight maps between palette scans.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

namespace Eon.Valid

variable {R : Roster} [ReelBase R] {S : Shape R} {D : Setting R}
  {a : ℕ} {q : Eon} {h : q.Valid S a}
  {i : R.I} {α : Type}

variable [Subsingleton R.I]
  [MarkerAPI R.p R.k R.n R.E] [PointMarkerAPI R.p R.k R.n R.E]

omit [ReelBase R] in
lemma lamp_name {K : Type} [Field K] [Algebra R.k K] [PerfectRing K R.p] [IsAlgClosed K]
    (x : S.atlas ⊤ (CommAlgCat.of R.k K)) (z : h.piece i _)
    (e : (S.forget le_top).app x = (h.project i).app z) :
    ∃ b, h.Named i b z ∧ b.data = x := by
  obtain ⟨z,rfl⟩ := h.spell_surj i z
  obtain ⟨_,r,f⟩ := h.sign_safe
  obtain ⟨C,s,d⟩ := Shape.ridgePoint r f h.fits z x e
  exact ⟨C,(h.named_spell ..).mpr s,d⟩

omit [ReelBase R] in
/-- As in `named_home_surj` of `Hears`, over any alg closed extension. -/
lemma lamp_named_surj {K : Type} [Field K] [Algebra R.k K] [PerfectRing K R.p] [IsAlgClosed K]
    (B : Badge S (CommAlgCat.of R.k K)) (z : h.piece i _)
    (e : B.low _ = (h.project i).app z) :
    ∃ k : R.JAll, h.Named i (k • B) z := by
  obtain ⟨C,s,d⟩ := lamp_name B.data z e
  obtain ⟨k,rfl⟩ := Badge.lamp_kin d.symm
  exact ⟨k,s⟩

variable [R.Valid] [S.SirenLaw] [S.EchoLaw]

lemma Echoes.reads {b r} {h' : Eon.Valid r S b}
    {β : Type} [Finite α] [Finite β]
    {x : D.Dye α} {y : D.Dye β}
    {j : R.JAll} {c : β → Option α}
    {u} (hu : h.Echoes h' i j c u)
    (hx : h.Clear x) (hy : h'.Clear y)
    (g : y.Reads j (R.pitch (j i)) c x (R.keystone q.t)) :
    u.Reads (h'.light i y) (h.light i x) := by
  suffices u.push (h'.light i y) = h.light i x by
    rw [←this]
    intro _ _ _ _; rfl
  apply eq_light hx
  intro K _ _ _ _ _ B d z l
  have hK : IsField (CommAlgCat.of R.k K) := Field.toIsField K
  have link := hu hK _ B ((h'.light i y).base B.inspector d).symm
  refine (link.marks (t := ⊥) g (fun k => ?_)
    ((shines_light hy).marks hK (lamp_named_surj _))).iff
    ((shines_light hx).marks hK (lamp_named_surj _)) z l
  rw [mul_smul, Badge.sector_smul]

end Eon.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
