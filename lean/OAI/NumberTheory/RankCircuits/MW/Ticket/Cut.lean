/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Ticket.Ticket

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale}
namespace Book

variable {κC : HX.Sig G} {C : HX G κC} {B : Book C} {X Y Z : C.Obj} {T : C.Obj}

namespace Label

open Ticket

def send (a : B.Label X) (U : X.Sub) (f : X ⟶ₕ T) : B.Ticket T := ⟨X,a,U,f⟩

def cut (a : B.Label X) (U : X.Sub) : B.Ticket X := a.send U (Hom.id X)

@[legal] theorem legal_send : Legal (@send G _ C B) := by unfold send; legal
@[legal] theorem legal_cut : Legal (@cut G _ C B) := by unfold cut; legal

variable (a : B.Label X) (b : B.Label Y)

theorem entropy_send (U) (f : X ⟶ₕ T) :
    (a.send U f).H = a.g U - a.g (U ⊓ f.ker) := rfl

theorem ker_id : (Hom.id X).ker = ⊥ := by ext; simp

theorem entropy_cut (U) : (a.cut U).H = a.g U := by
  simp [cut, entropy_send, ker_id]

variable {a b}

theorem Arrow.sendLE {f} (h : a.Arrow b f)
    {U V} (i : f.image U ≤ V) : a.send U f ≤ b.cut V :=
  Factor.le ⟨_,h,fun hx => ⟨i (f.mem_image_of_mem hx),by simp [cut,send]⟩⟩


theorem Arrow.cutLE {b : B.Label X} (h : a.Arrow b (Hom.id X))
    {U V} (i : U ≤ V) : a.cut U ≤ b.cut V := by
  apply h.sendLE
  intro o x hx
  obtain ⟨y,hy,rfl⟩ := Hom.mem_image.mp hx
  simpa using i hy

theorem cut_mono (a : B.Label X) : Monotone a.cut :=
  fun _ _ => a.arrow_id.cutLE

theorem botCut (a : B.Label X) (P : B.Ticket X) : a.cut ⊥ ≤ P := by
  refine Factor.le ⟨_,a.arrow_zero P.a,?_⟩
  simp [cut,send]

theorem Arrow.mCut {f} (h : a.Arrow b f) (U V) :
    (a.send U f).m (b.cut V) =ₐ[B.r] a.g U - a.g (f.stop U V) := by
  let J := U.prod V ⊓ (f.copair (Hom.id Y)).ker
  have lo : a.g (f.stop U V) ≤ₐ[B.r] (a.prod b).g J := by
    apply (a.arrow_id.pair h.neg).graph
    · rw [Hom.image_le]
      intro o x
      simp [J]
    · intro o x
      simp
      exact fun _ _ e _ => e
  have hi : (a.prod b).g J ≤ₐ[B.r] a.g (f.stop U V) := by
    apply (a.arrow_fst b).graph
    · rw [Hom.image_le]
      intro o x
      simp [J]
      intro u v e
      rw [eq_neg_of_add_eq_zero_left e]
      simpa using And.intro u v
    · intro o x
      simp [J]
      intro _ _ e z
      have er : x.snd = 0 := by simpa [z] using e
      ext <;> simp [z,er]
  unfold Ticket.m
  rw [entropy_cut]
  change (a.prod b).g (U.prod V) - (a.prod b).g J - _ =ₐ[B.r] _
  trop [a.g_prod b U V]


theorem Arrow.bound {f} (h : a.Arrow b f) (U V) :
    a.send U f ⊔ b.cut V ≤ b.cut (f.pass U V) :=
  supLE (h.sendLE le_sup_left) (b.cut_mono le_sup_right)

/-- Exact evaluation of the grading defect as a conditional entropy. -/
theorem Arrow.defect {f} (h : a.Arrow b f) (U V) :
    (b.cut (f.pass U V)).m (a.send U f ⊔ b.cut V) =ₐ[B.r]
      a.d (f.stop U V) + b.d (f.pass U V) - (a.d U + b.d V) := by
  trop only [diff (h.bound U V),h.mCut U V,h.gap U V,
    b.entropy_cut (f.pass U V),b.entropy_cut V]

theorem join_defect (a : B.Label X) (U V) :
    (a.cut (U ⊔ V)).m (a.cut U ⊔ a.cut V) =ₐ[B.r]
      a.d (U ⊓ V) + a.d (U ⊔ V) - (a.d U + a.d V) := by
  simpa [cut] using a.arrow_id.defect U V

end Label
end Book
end OAI.NumberTheory.RankCircuits.MW
