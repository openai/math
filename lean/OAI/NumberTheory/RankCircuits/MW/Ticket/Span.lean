/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Ticket.Diamond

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

theorem sectionLE {a : B.Label X} {b : B.Label Y}
    {f : X ⟶ₕ Y} {g} (h : b.Arrow a g) (e : f.comp g = Hom.id _) :
    b.cut ⊤ ≤ a.send ⊤ f := by
  refine Factor.le ⟨_,h,?_⟩
  simp only [cut,send]
  intro o x _
  constructor
  · simp
  · rw [←e]; simp

theorem CRT.span {b c d : B.Label X} (t : b.CRT c d)
    {a : B.Label Y} {f : Y ⟶ₕ X}
    (l : ∃ g, c.Arrow a g ∧ f.comp g = Hom.id _)
    (r : ∃ g, d.Arrow a g ∧ f.comp g = Hom.id _) :
    b.cut ⊤ ≤ a.send ⊤ f := by
  obtain ⟨_,i,j⟩ := l
  obtain ⟨_,k,s⟩ := r
  exact LE.le.trans t (supLE (sectionLE i j) (sectionLE k s))

theorem max_prod : (⊤ : X.Sub).prod (⊤ : Y.Sub) = ⊤ := by ext; simp

theorem send_sup {a : B.Label X} {b : B.Label Y} {f : X ⟶ₕ T} {g : Y ⟶ₕ T} :
    (a.prod b).send ⊤ (f.copair g) = a.send ⊤ f ⊔ b.send ⊤ g := by
  rw [← max_prod]
  rfl


/-- If a map is surjective, spanning is equivalent to upper bound on
the degree on the kernel. -/
theorem Arrow.span_iff {a : B.Label X} {b : B.Label Y} {f} (h : a.Arrow b f)
    (surj : f.Surjective) :
    b.cut ⊤ ≤ a.send ⊤ f ↔ a.d f.ker + b.d ⊤ ≤ₐ[B.r] a.d ⊤ := by
  have e : B.len f.ker + B.len (⊤ : Y.Sub) = B.len (⊤ : X.Sub) := by
    simpa [surj.range] using B.len_stop_pass f ⊤ ⊥
  have k : (b.cut ⊤).m (a.send ⊤ f) =ₐ[B.r] b.g ⊤ - (a.g ⊤ - a.g f.ker) := by
    simpa [entropy_cut, entropy_send] using diff
      (show a.send ⊤ f ≤ b.cut ⊤ from h.sendLE le_top)
  have z : b.g ⊤ - (a.g ⊤ - a.g f.ker) = a.d f.ker + b.d ⊤ - a.d ⊤ := by
    cash only [e] unfold [g]
  rw [le_iff]
  trop only [k,z]

theorem crt_from_diag {a b c : B.Label X}
    (l : b.Arrow a (Hom.id _)) (r : c.Arrow a (Hom.id _))
    (diag : (b.prod c).d ((Hom.id X).copair (Hom.id X)).ker ≤ₐ[B.r]
      b.d ⊤ + c.d ⊤ - a.d ⊤) :
    a.CRT b c := by
  unfold CRT
  change a.cut ⊤ ≤ b.send ⊤ (Hom.id X) ⊔ c.send ⊤ (Hom.id X)
  have surj : ((Hom.id X).copair (Hom.id X)).Surjective := by
    intro _ x; exact ⟨x.pair 0, by simp⟩
  rw [←send_sup, (l.copair r).span_iff surj]
  have e := b.d_prod c ⊤ ⊤
  rw [max_prod] at e
  trop only [diag,e]

/-- Grading both sides of an exact complex. -/
theorem complex {a : B.Label X} {b : B.Label Y} {c : B.Label Z}
    {f g} (hf : a.Arrow b f) (hg : b.Arrow c g)
    (exactness : f.range = g.ker) (surj : g.Surjective)
    (span : c.cut ⊤ ≤ b.send ⊤ g)
    (budget : b.d ⊤ ≤ₐ[B.r] a.d ⊤ + c.d ⊤)
    (U : Y.Sub) :
    b.d U ≤ₐ[B.r] a.d (f.preimage U) + c.d (g.image U) := by
  have k := hf.grade ⊤ (U ⊓ g.ker)
  have p : f.stop ⊤ (U ⊓ g.ker) = f.preimage U := by ext; simp [← exactness]

  have q : f.pass ⊤ (U ⊓ g.ker) = g.ker := by
    rw [Hom.pass, Hom.image_top, exactness, sup_eq_left.mpr inf_le_right]
  rw [p,q] at k
  trop only [k,hg.image U,(hg.span_iff surj).mp span,budget]

end Label
end Book
end OAI.NumberTheory.RankCircuits.MW
