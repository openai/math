/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Token

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj}

/-- Good squared distance, with no RMS loss at infinity. -/
structure Cost (A B : X.Flag) (q : ℝ) : Prop where
  ui : A.unitPt.UI B.unitPt
  sq : HasSt (A.nd B ^ 2) q

lemma back_zero (θ : ℝ) : back θ 0 = 0 := by simp [back]

lemma flat_back {P : Type*} [Lattice P] [Zero P] [Velo.Kit P] {f : Phase → P}
    (h : Flat f) (θ : ℝ) :
    Flat (fun x => f (back θ x)) := by
  have a (x y) : back θ (x+y) = back θ x + back θ y := by ext <;> simp [back] <;> ring
  have m (q : ℝ) (x) : back θ (q • x) = q • back θ x := by ext <;> simp [back] <;> ring
  refine ⟨⟨by rw [back_zero,h.base], fun x y z => by rw [a,a,h.move]⟩,?_⟩
  intro x t; dsimp only; rw [m]; exact h.speed _ t


lemma grid_ready {P : Board G} (b : Body P X) (θ : ℝ) (Y : Phase → X.Flag)
    (horiz : ∀ x y z, Cost (Y (x,z)) (Y (y,z)) ((x-y)^2 * 2))
    (vert : ∀ x y z, Cost (Y (z,x)) (Y (z,y)) ((x-y)^2 * 2))
    (link : ∀ k, (b.run k).nd (Y (back θ (P.dir k))) ≺ 1) : b.Ready := by
  have o := link P.o
  rw [P.dir_o,back_zero] at o
  have d : (Y 0).nd b.base ≺ 1 := by rw [Flag.nd,Arena.Pt.d_comm]; exact o
  have ui (v : Phase) : (Y v).unitPt.UI b.focus.center :=
    (horiz v.1 0 v.2).ui.trans ((vert v.2 0 0).ui.trans (.of_tiny d))
  let f (v : Phase) := b.focus.proj (Y v).unitPt (ui v)
  have s (v) : (f v).Seen (Y v).unitPt := b.focus.seen_proj _
  have hor (x y z) : D (f (x,z)) (f (y,z)) = (x-y)^2*2 :=
    ((s _).D (s _)).unique (horiz x y z).sq
  have g : Flat f := by
    apply (Runs.flat (g := fun x => f (x,0)) (fun x y => hor x y 0)
      ((s 0).unique (b.tangent_zero.of_tiny d))).grid (k := 2) (fun _ => rfl)
    · exact fun z x y => ((s _).D (s _)).unique (vert x y z).sq
    · exact fun x y => ⟨_,fun z => (hor x y z).le⟩


  exact ⟨⟨_,flat_back g θ⟩,fun k => (s _).of_tiny (link k)⟩
