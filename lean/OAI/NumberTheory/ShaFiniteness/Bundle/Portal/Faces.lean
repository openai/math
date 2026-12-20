module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Frame
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Laws
import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Has
import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Spec

/-!
# Passing reductions through the horizontal limit
-/

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage WC

variable {V I : Type} {wt : V → ℝ} {s : ScoreScale I} {W : I → WC wt}

variable {C : Stage} {H : V → Stage} {M : ∀ v, (H v).Motion}

namespace PortalFrame

variable {P : PortalFrame s W C M}

variable [∀ i, (W i).Sound] {A : BundleFam W}

section
variable {x : C.Obj} (c : P.cold.Link A.obj x)
variable {v : V} {y : Tower (M v)} (l : (P.swing v).TLink (A.loc v) y)

private theorem rank (X : A.obj.Cuts) :
    (l.sub (fun i => (A i).red v (X i))).rank = len (c.cut X) := by
  have h := l.reads_sub_rank (fun i => (A i).red v (X i))
  rw [P.unit,one_mul] at h
  refine h.unique ((c.reads_len X).congr fun i => ?_)
  rw [(W i).unit,one_mul,(A i).rank_red]

variable [(H v).Strict]

private theorem mono {X Y : A.obj.Cuts} (h : c.cut X ≤ c.cut Y) :
    l.sub (fun i => (A i).red v (X i)) ≤ l.sub (fun i => (A i).red v (Y i)) := by
  let Z := fun i => X i ⊓ Y i
  refine le_trans ?_ (l.sub_mono (.of_forall fun i => (A i).red_mono v (show Z i ≤ _ from inf_le_right)))
  apply le_of_eq
  symm
  apply Tower.Sub.eq_of_rank
  · exact l.sub_mono (.of_forall fun i => (A i).red_mono v inf_le_left)
  · rw [rank c l, rank c l, c.cut_inf X Y, inf_eq_left.mpr h]

private theorem exists_red :
    ∃ red : x.Cut → y.Sub, Monotone red ∧
      ∀ X, l.sub (fun i => (A i).red v (X i)) = red (c.cut X) := by
  choose lift eq using c.cut_surj
  refine ⟨fun u => l.sub (fun i => (A i).red v (lift u i)), ?_, ?_⟩
  · exact fun u v h => mono c l (by rwa [eq,eq])
  · exact fun X => le_antisymm (mono c l (by rw [eq])) (mono c l (by rw [eq]))

end

variable [∀ v, (H v).Strict]

theorem contour (ha : s.FitsBundle A)
    {x : C.Obj} {y : ∀ v, Tower (M v)} {L : ∀ v, (y v).Lat}
    (c : P.cold.Link A.obj x) (h : ∀ v, (P.swing v).TLink (A.loc v) (y v))
    (base : ∀ v, (h v).Join (fun i => (A i).base v) (L v)) :
    ∃ red mono, P.Ready A ⟨⟨x,y,red,mono⟩,L⟩ c h := by
  choose red mono track using fun v => exists_red c (h v)
  exact ⟨red,mono,ha,base,track⟩

theorem has (P : PortalFrame s W C M) (ha : s.FitsBundle A) :
    ∃ F c h, P.Ready A F c h := by
  have fits (v) : s.FitsTower (A.loc v) :=
    ha.vol.congr fun i => by rw [(W i).unit,one_mul,(A i).rank_loc]
  choose y h bd using fun v =>
    (P.swing v).hasTower (fits v) (fun i => (A i).base v)
  obtain ⟨_,_,hx⟩ := contour ha (P.cold.root ha.vol) h (fun v => (bd v).join)
  exact ⟨_,_,_,hx⟩

namespace Ready

variable {F c h} (e : P.Ready A F c h)
omit [∀ v, (H v).Strict]
include e

theorem rank_red (v X) : (F.red v X).rank = len X := by
  obtain ⟨U,rfl⟩ := c.cut_surj X
  rw [← e.track]
  exact rank c (h v) U

theorem red_bot (v) : F.red v ⊥ = ⊥ := by
  rw [← c.cut_bot, ← e.track]
  simp

theorem red_top (v) : F.red v ⊤ = ⊤ := by
  rw [← c.cut_top, ← e.track]
  simp

end Ready
end PortalFrame

end OAI.NumberTheory.ShaFiniteness
