module

public import OAI.NumberTheory.Langlands.Reread
public import OAI.NumberTheory.Langlands.ArrayScore
import OAI.NumberTheory.Langlands.IsoA.MapNorm
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Grading an upper-triangular array. -/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open bipro

variable {C : Ac} [Abel C] [Measured C] {I : Type*} [Finite I]
variable (o : LinearOrder I)
  {X Y : I → C} (e : IsoA (bipro X) (bipro Y)) (d : ∀ i, IsoA (X i) (Y i))

lemma Sb.upper_head (hu : ∀ i j, i < j → entry e.hom j i = 0)
    (hd : ∀ i, entry e.hom i i = (d i).hom)
    (U : ∀ i, Sb (X i)) :
    Sb.prodPi ((e.sub (Sb.prodPi U)).head o) =
      Sb.prodPi (fun i => (d i).sub (U i)) := by
  symm
  apply eq_of_le_of_rk_ge
  · refine Sb.prodPi_le_prodPi.mpr fun i => ?_
    rintro _ ⟨x,hx,rfl⟩
    have hi : bipro.incl X i x ∈ Sb.prodPi U := by
      rw [← Mor.mem_pull, Sb.pull_incl_prodPi]
      exact hx
    refine (Sb.mem_head ..).mpr ⟨_, ⟨_,hi,rfl⟩, ?_, ?_⟩
    · intro j hj
      have hj' : entry e.hom j i x = 0 := by rw [hu i j hj]; simp
      simpa [entry] using hj'
    · rw [← hd]
      simp [entry]
  · let := Fintype.ofFinite I
    change (len C).sb (Sb.prodPi ((e.hom.push (Sb.prodPi U)).head o)) ≤
      (len C).sb (Sb.prodPi (fun i => (d i).hom.push (U i)))
    simp only [Length.sb_prodPi, Length.sum_sb_head, (len C).sb_push_monic e.hom_monic,
      fun i => (len C).sb_push_monic (d i).hom_monic]
    exact le_rfl

variable [LengthComplete C]

lemma Score.upper_reread (hu : ∀ i j, i < j → entry e.hom j i = 0)
    (hd : ∀ i, entry e.hom i i = (d i).hom)
    (F : ∀ i, Score (Sb (X i))) :
    (e.score (Score.direct F)).reread o =
      Score.direct (fun i => (d i).score (F i)) := by
  apply Score.ext
  funext t
  simp only [Score.reread, Score.ge_direct, Score.ge_head, IsoA.ge_score]
  exact Sb.upper_head o e d hu hd _

variable {U V : C}

lemma IsoA.nd2_le_upper [Nonempty I]
    (a : IsoA U V) (b : IsoA (copies I U) (copies I V))
    (hu : ∀ i j, i < j → entry b.hom j i = 0)
    (hd : ∀ i, entry b.hom i i = a.hom)
    {F : Score (Sb U)} {G : Score (Sb V)} (hf : F.L2) (hg : G.L2) :
    G.nd2 (a.score F) ≤ (G.diag I).nd2 (b.score (F.diag I)) := by
  refine le_trans ?_ (Score.nd2_reread_le (hg.mapScore _)
    ((b.l2_score_iff _).mpr (hf.mapScore _)) o)
  change _ ≤ ((G.diag I).reread o).nd2
    ((b.score (Score.direct (fun _ => F))).reread o)
  have h : (G.diag I).reread o = G.diag I :=
    Score.ext (funext fun t => by simp [Score.reread])
  rw [Score.upper_reread o b (fun _ => a) hu hd, h]
  apply ((copies.rankHom I V).nd2_mapScore _ G (a.score F)).ge
  rw [copies.scale_rankHom]
  exact_mod_cast Nat.card_pos (α := I)

end OAI.NumberTheory.Langlands
