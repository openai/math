/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Loom

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

namespace HX.Obj.Sub

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

theorem flag_box (u : V.Sub) : u.flag.box 1 :=
  u.flag_within.mono (by trop) le_rfl

theorem flag_fits (u : V.Sub) (g : Scale) : u.flag.Fits g :=
  ⟨1,by trop,u.flag_box⟩

end HX.Obj.Sub

namespace Arena.Obj

variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ} (V W : (C.views g).Obj)

def flashFlag (u : V.carrier.Sub) : V.Pt :=
  V.project u.flag (u.flag_fits _)

@[legal] theorem legal_flashFlag : Legal (@flashFlag G g κ C) := by unfold flashFlag; legal

theorem projects_flashFlag (u) : V.Projects u.flag (V.flashFlag u) :=
  V.projects_project ..

theorem flashFlag_box (u) : (V.flashFlag u).box 1 :=
  (V.projects_flashFlag u).box (by rtrop) u.flag_box

variable {V W} {I : NSA.Obj.{0}} [G.Small I]

theorem Loom.raw_flag (D : V.Loom W I) (u : I → V.carrier.Sub) (l : Legal u) :
    D.raw (fun i => (u i).flag) = (D.iso.image (Sub.pi u)).flag := by
  ext1 t
  simp only [raw, Iso.cut_move,Flag.cut_pi,Sub.cut_flag]
  split_ifs <;> simp (disch := licit)

theorem Loom.map_flashFlag [HFinite I] [Nonempty I] [g.Small I] (D : V.Loom W I)
    (u : I → V.carrier.Sub) (p : (V.batch I).Pt)
    (h : ∀ i, p.atIdx i = V.flashFlag (u i)) (l : Legal u) :
    D.map p = W.flashFlag (D.iso.image (Sub.pi u)) := by
  refine Loom.Relation.eq ⟨fun i => (u i).flag, by legal,
    fun i => by rw [h]; exact V.projects_flashFlag _, ?_⟩
  rw [D.raw_flag _ l]
  exact W.projects_flashFlag _

end Arena.Obj
end OAI.NumberTheory.RankCircuits
