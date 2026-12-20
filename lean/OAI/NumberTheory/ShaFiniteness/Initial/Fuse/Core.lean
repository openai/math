module

public import OAI.NumberTheory.ShaFiniteness.Initial.Fuse.Picture
public import OAI.NumberTheory.ShaFiniteness.FS.Tie
import OAI.NumberTheory.ShaFiniteness.Initial.Fuse.Uniform

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Square
open Filter Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open Stage Stage.Obj Tower WC WC.Bundle

variable {D : Script} {S : Square D} [TapeTheory]
variable {s : S.menu} {X Y : S.tape.Cut} {f : D.R}
variable {d w w' r : ℝ} {u : FinPlace D.K}

namespace Show
variable (h : S.Show)
include h

private theorem fuse (hx : S.Frugal S.tape X) (hy : S.Frugal S.tape Y) (hf : f.Good D.n) :
    let K := X ⊓ (S.tape.act f).comap Y
    let I := (S.tape.act f).map X ⊔ Y
    (S.Frugal S.tape K ∧ S.Frugal S.tape I) ∧
    ∀ s, S.pic s K = S.pic s X ⊓ ((S.slot s).vert f).comap (S.pic s Y) := by
  intro K I

  let P := fun s => S.pic s X ⊓ ((S.slot s).vert f).comap (S.pic s Y)
  have le (s) : S.pic s K ≤ P s :=
    le_inf (S.pic_mono s inf_le_left)
      ((Obj.Hom.gc ..).mp (S.vert_pic s hf ((Obj.Hom.gc ..).mpr inf_le_right)))
  have total (s) : len (P s) + len (S.pic s I) = s.val.width * (len K + len I) := by
    unfold K I P
    rw [S.pic_image s hx.1 hy.1 hf, Obj.Hom.len_grade, Obj.Hom.len_grade,
      h.len_pic hx s, h.len_pic hy s, mul_add]
  obtain ⟨hk, hi⟩ := h.frugal_pair (X := K) (Y := I) (hx.1.inf (hy.1.comap hf))
    ((hx.1.map hf).sup hy.1)
    (fun s => (add_le_add (len_mono (le s)) le_rfl).trans_eq (total s))
  refine ⟨⟨hk, hi⟩, fun s => eq_of_len_eq (le s) ?_⟩
  apply add_right_cancel (b := len (S.pic s I))
  rw [total, h.len_pic hk s, h.len_pic hi s, mul_add]

theorem core : S.Core (S.Frugal S.tape) (fun s X => S.scene (S.tape.sat X) s) := by
  suffices S.Core (S.Frugal S.tape) S.pic from this
  exact
    { adm := fun hx => hx.1.adm
      bot := ⟨S.tape.small_bot, fun s => by
        change len (S.pic s ⊥) ≤ _
        simp [S.pic_bot]⟩
      top := ⟨S.tape.small_top, fun s => by
        rw [S.tape.len_top, mul_one]
        exact (len_mono le_top).trans_eq ((Obj.len_top _).trans (S.slot_vol s))⟩
      grade hx hy _ hf := (h.fuse hx hy hf).1
      show_grade s _ _ hx hy _ hf :=
        ⟨(h.fuse hx hy hf).2 s, S.pic_image s hx.1 hy.1 hf⟩
      split s _ hx := S.split_pic s hx.1.adm
      len_branch s σ _ hx := (h.len_branch hx s σ).trans (by ring)
      cal_branch s σ X hx :=
        h.radial (S.tape.sat X) σ (fun z => h.len_branch hx z σ)
          (fun z => (S.stable_pic z hx.1.adm).branch σ) s }

end Show
end OAI.NumberTheory.ShaFiniteness.Square
