module

public import OAI.NumberTheory.Langlands.Reread
import OAI.NumberTheory.Langlands.IsoA.MapNorm

/-! # Taking heads on a grid -/

public section
namespace OAI.NumberTheory.Langlands

open scoped Ac
open bipro

variable {C : Ac} [Abel C] {S T : Type*} [Finite S] [Finite T]
    {X : S → C} {Y : T → C}

lemma Mor.Sends.head_rows
    (o : LinearOrder S) (p : LinearOrder T)
    {f : Mor (bipro X) (bipro Y)} {U : Sb (bipro X)} {V : Sb (bipro Y)}
    (h : f.Sends U V) (i : T → S) (hi : StrictMono i)
    (g : ∀ t, Mor (X (i t)) (Y t))
    (he : ∀ t, f ≫ₐ proj Y t = proj X (i t) ≫ₐ g t) :
    f.Sends (Sb.prodPi (U.head o)) (Sb.prodPi (V.head p)) := by
  have e (t x) : proj Y t (f x) = g t (proj X (i t) x) := by
    rw [← Mor.seq_apply, he, Mor.seq_apply]
  intro x hx t
  obtain ⟨y,hy,hys,hyt⟩ := (Sb.mem_head ..).mp (hx (i t))
  refine (Sb.mem_head ..).mpr ⟨_, h hy, fun t' ht' => ?_, ?_⟩
  · rw [e, hys _ (hi ht'), Mor.map_zero]
  · rw [e, hyt, e]

variable [Measured C] [LengthComplete C]

lemma Score.rk_reread (F : Score (Sb (bipro X))) (o : LinearOrder S) (t) :
    rk ((F.reread o).ge t) = rk (F.ge t) := by
  let := Fintype.ofFinite S
  change (len C).sb (Sb.prodPi ((F.ge t).head o)) = _
  rw [Length.sb_prodPi, Length.sum_sb_head]
  rfl

namespace IsoA

variable {W : C}
  (e : IsoA (bipro X) W)
  (o : LinearOrder S)

@[expose]
noncomputable def reread (F : Score (Sb W)) :=
  e.score ((e.symm.score F).reread o)

lemma nd2_reread_le {F G : Score (Sb W)} (hf : F.L2) (hg : G.L2) :
    (e.reread o F).nd2 (e.reread o G) ≤ F.nd2 G := by
  unfold reread
  rw [nd2_score]
  refine (Score.nd2_reread_le (by simpa) (by simpa) _).trans ?_
  rw [nd2_score]

lemma rk_reread (F : Score (Sb W)) (t) : rk ((e.reread o F).ge t) = rk (F.ge t) := by
  simp [reread, Score.rk_reread]


variable {J : T → Type*} [∀ t, Finite (J t)] {Z : ∀ t, J t → C}

lemma reread_direct (e : IsoA (bipro X) (bipro fun t => bipro (Z t))) [p : ∀ t, LinearOrder (J t)]
    (i : ∀ t, J t → S) (hi : ∀ t, StrictMono (i t))
    (g : ∀ t j, Mor (X (i t j)) (Z t j))
    (he : ∀ t j, e.hom ≫ₐ proj _ t ≫ₐ proj (Z t) j = proj X (i t j) ≫ₐ g t j)
    (F : ∀ t, Score (Sb (bipro (Z t)))) :
    e.reread o (Score.direct F) = Score.direct (fun t => (F t).reread (p t)) := by
  apply Score.ext
  funext x
  apply eq_of_le_of_rk_ge
  · rw [reread, ge_score, Score.ge_direct]
    refine Sb.le_prodPi_iff.mpr fun t => ?_
    change (proj _ t).push (e.hom.push _) ≤ _
    rw [← Mor.seq_push, ← Mor.sends_iff_push]
    apply Mor.Sends.head_rows o (p t) _ (i t) (hi t) (g t) (by simpa using he t)
    rw [Mor.sends_iff_push, Mor.seq_push]
    change (proj _ t).push ((e.score _).ge x) ≤ _
    rw [score_symm_score, Score.ge_direct, Sb.push_proj_prodPi]
  · let := Fintype.ofFinite T
    rw [rk_reread, Score.ge_direct, Score.ge_direct]
    change (len C).sb _ ≤ (len C).sb _
    rw [Length.sb_prodPi, Length.sb_prodPi]
    exact Finset.sum_le_sum fun t _ => ((F t).rk_reread _ _).le

end IsoA
end OAI.NumberTheory.Langlands
