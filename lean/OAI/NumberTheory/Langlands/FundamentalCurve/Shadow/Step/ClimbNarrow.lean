module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Narrowing a graph target
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {A B C : R.Bundle}
variable {f : Mor A.gen C.gen} {g : Mor A.gen B.gen} (l : Mor B.obj C.obj)
variable (hf : A.Rat C f) (hg : A.Rat B g)
variable (h : g ≫ₐ B.map C l = f) (mono : (B.map C l).Monic)

include hf hg h mono


public theorem narrow_graph :
    A.graph B g = (bip.map (aid _) l).pull (A.graph C f) := by
  apply eq_of_forall_le_iff
  intro U
  rw [← Mor.push_le_iff, ← U.range_incl, ← Mor.range_seq]
  conv_lhs => rw [← bip.lift_eta U.incl,← hg.roof_iff]
  rw [← bip.lift_eta (U.incl ≫ₐ bip.map _ _),← hf.roof_iff]
  unfold Bundle.Roof
  simp only [Mor.seq_assoc,bip.map_fst,bip.map_snd,Mor.seq_aid]
  rw [← h,← Mor.seq_assoc,← Mor.seq_assoc U.incl,
      ← Bundle.mapIn_seq_map B C,mono.cancel]


public theorem narrow_im :
    A.im B g = l.pull (A.im C f) := by
  rw [Bundle.im,Bundle.im,narrow_graph l hf hg h mono]
  ext y
  rw [Mor.mem_push,Mor.mem_pull,Mor.mem_push]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨bip.map (aid _) l p,hp,by rw [← Mor.seq_apply,bip.map_snd,Mor.seq_apply]⟩
  · rintro ⟨p,hp,e⟩
    refine ⟨bip.pair (bip.fst.act p) y,?_,bip.snd_pair ..⟩
    rw [Mor.mem_pull]
    have : bip.map (aid _) l (bip.pair (bip.fst.act p) y) = p := by
      rw [← bip.pair_eta ((bip.map _ _).act _),← Mor.seq_apply,← Mor.seq_apply,
        bip.map_fst,bip.map_snd,Mor.seq_aid,Mor.seq_apply,bip.fst_pair,bip.snd_pair,
        ← e,bip.pair_eta]
    rwa [this]

public theorem narrow_domain :
    A.domain B g ≤ A.domain C f ∧
    (A.src C f).pull (A.domain B g) = (A.tgt C f).pull l.range := by
  change bip.fst.push (A.graph B g) ≤ bip.fst.push (A.graph C f) ∧
    (A.src C f).pull (bip.fst.push (A.graph B g)) = _
  rw [narrow_graph l hf hg h mono]
  constructor
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Mor.mem_push.mp hx
    exact Mor.mem_push.mpr ⟨bip.map (aid _) l p,hp,by
      rw [← Mor.seq_apply,bip.map_fst,Mor.seq_aid]⟩
  ext x
  rw [Mor.mem_pull,Mor.mem_pull,Mor.mem_push,Mor.mem_range]
  constructor
  · rintro ⟨p,hp,e⟩
    rw [Mor.mem_pull, ← Sb.range_incl (A.graph C f), Mor.mem_range] at hp
    obtain ⟨z,hz⟩ := hp
    have zx : z = x := by
      apply hf.src_monic
      rw [← e,Bundle.src,Mor.seq_apply,hz,← Mor.seq_apply,bip.map_fst,Mor.seq_aid]
    subst z
    refine ⟨bip.snd.act p,?_⟩
    rw [Bundle.tgt,Mor.seq_apply,hz,← Mor.seq_apply (bip.map ..),bip.map_snd,Mor.seq_apply]
  · rintro ⟨y,e⟩
    refine ⟨bip.pair (A.src C f x) y,?_, bip.fst_pair ..⟩
    rw [Mor.mem_pull]
    apply (Sb.range_incl (A.graph C f)).le
    refine Mor.mem_range.mpr ⟨x,?_⟩
    rw [← bip.pair_eta ((bip.map _ _).act _),
      ← Mor.seq_apply (bip.map ..),← Mor.seq_apply (bip.map ..),
      bip.map_fst,bip.map_snd,Mor.seq_aid,Mor.seq_apply,bip.fst_pair,bip.snd_pair,
      e, Bundle.src,Bundle.tgt,Mor.seq_apply,Mor.seq_apply,bip.pair_eta]

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step
