module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Casing.OK.Horn
import OAI.NumberTheory.Langlands.PostIso
import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Libretto on a narrowed effective range of widths
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Casing.OK

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}
open ED
variable [Division]
variable {d : Type} [Fintype d]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
variable {c : L.Casing l d} {w : ℝ} {f g : Profile q.G} {W : Width d}
variable (h : c.OK)
include h

omit h in
public lemma wireCmp (c : L.Casing l d) (w : ℝ) :
    (c.tape w).Natural ((c.F.TH (stand q) w).post c.map.bundleAF)
      (c.F.domain w) (fun W => (c.map.iso.app (c.wire w W)).inv) :=
  fun _ _ _ _ a => c.map.iso.inv_natural ((c.wire w).map a)

lemma natural (hf : l.SlotOK 0 f) :
    (c.tape w).Natural (c.slot w f) (c.F.domain w) (fun W => (c.horn w f W).arrow) :=
  (wireCmp c w).seq ((h.lift.eval w hf).post c.map.bundleAF)

variable [L.Outlook]

omit h in
lemma sim (c : L.Casing l d) :
    (lie q).hScalar.Similarity L.hScalar c.map.bundleT 1 :=
  WireSys.Sub.based_similarity (Outlook.ambient_valid L) c.map

public lemma rank (hf : l.SlotOK 0 f) (W) :
    brank (c.slot w f W) = f.mass := by
  let X := c.input w f W
  have g := (lie q).D.sub.realize_similarity (Outlook.ambient_valid L) false
  exact ((sim c).rank X).trans ((g.rank X).symm.trans ((brank_iso
    ((h.lift.slot w hf).cmp_iso W).iso).trans (h.facts.rank w hf W)))

public lemma slotFamily (hf : l.SlotOK 0 f) :
    L.hScalar.Family Set.univ (c.slot w f) :=
  ⟨Outlook.valid, Upper.univ, (h.lift.slot w hf).pencil.post
    (Outlook.valid (L := L)).effective (sim c).preserves⟩

public lemma tapeFamily (hp : 0 < w) :
    L.hScalar.Family (c.F.domain w) (c.tape w) := by
  have e : (c.F.domain w).Nonempty := ⟨0,h.valid.score.zero_mem hp⟩
  have eff := (Outlook.valid (L := L)).effective
  exact ⟨Outlook.valid, h.valid.score.upper e,
    ((h.lift.tape e).post eff (sim c).preserves).iso eff
      ((wireCmp c w).isoOn fun _ _ => IsoA.inv_isIso _).symm⟩

public lemma reads (hf : l.SlotOK 0 f) (hg : l.SlotOK 0 g) (pos : 0 < f.mass)
    (e : w = f.mass + g.mass) :
    (c.libretto w f g).Reads (c.F.domain f.mass) := by
  have u := h.valid.score.upper ⟨_,h.valid.score.zero_mem pos⟩
  have cmp : ∀ W ∈ c.F.domain f.mass, g.mass < c.eff w W := by
    intro W hW
    unfold eff
    change 0 < f.mass + c.F.shift W at hW
    linarith
  have sub : c.F.domain f.mass ⊆ c.F.domain w :=
    fun _ hW => g.mass_nonneg.trans_lt (cmp _ hW)
  have hp : 0 < w := e.symm ▸ add_pos_of_pos_of_nonneg pos g.mass_nonneg
  exact {
    slot := ⟨(h.slotFamily hf).pencil,pos.trans_eq (h.rank hf _).symm⟩
    tape := ⟨Outlook.valid,u,(h.tapeFamily hp).pencil.mono u.domain sub⟩
    cap := ⟨Outlook.valid,u,(h.slotFamily hg).pencil.mono u.domain (Set.subset_univ _)⟩
    epi W hW := h.epic (sub hW) hg (cmp W hW)
    u := (h.natural hg).mono sub
    v := (h.natural hf).mono sub
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Casing.OK
