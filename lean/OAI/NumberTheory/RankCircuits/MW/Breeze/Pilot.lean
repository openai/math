/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Breeze.Kiwi
public import OAI.NumberTheory.RankCircuits.MW.Palette.Ink
public import OAI.NumberTheory.RankCircuits.Freeze.Plain

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Breeze
open NSA Growth ScaleSeq HX HX.Obj Square Igneous Freeze

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

variable [PlaceAPI] [SQ.Passage]
variable {z : Archive} {T : Torch z} {S : Stage z.main} {R : Rotor (booth T) S}


open scoped Palette

section
variable {C : Cabinet} {s : Slot} {x : C.Line}

theorem play_pilot (l : C.z.Live s) (w : C.Works x) (h : C.Clear x) :
    C.play s x = C.z.pilot s (C.z.vert (C.mat x)) := by
  have e : C.z.ReadyPilot (C.z.vert (C.mat x)) :=
    ⟨by rw [C.z.priceB_vert]; trop,
    fun _ => by rw [Params.vert_apply]; exact w.bright.full⟩
  apply Iso.hom_injective
  rw [w.sound l,C.z.pilot_hom l e]
  exact listen_ver l w.soft (by trop)

variable {S : Stage C.z} {R : Rotor C S} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem valid_mark (P : Palette R ι) :
    C.Works P.mark ∧ C.Clear P.mark := by
  unfold Palette.mark
  apply Finset.prod_induction _ (fun x => C.Works x ∧ C.Clear x)
  · exact fun _ _ a b => ⟨a.1.mul b.1,a.2.mul b.2⟩
  · exact ⟨C.works_one,C.clear_one⟩
  · intro i _
    have h := P.mark_seed i
    exact ⟨h.works _,by trop [C.price_lamp (P.x i) h.main,h.mod]⟩

end

theorem play_cold {s : Slot} (l : z.main.Live s) {u : Wave z.E}
    (w : (booth T).Works u) (h : (booth T).Clear u) :
    (booth T).play s u = T.cold s (plain z u) := by
  rw [play_pilot (C := booth T) l w h,booth_vertical T,Torch.cold,plain,T.branch_uniform]
  rfl



namespace Kiwi
variable (k : Kiwi R)

theorem mark :
    k.fruit.mark = Freeze.mark k.c (k.j • T.y) := by
  let g (m : Finset (Dot z.E)) : Wave z.E :=
    ★[d := Igneous.job z.E, w := k.j • T.y,c := k.c]
      (fun p => ∏ i ∈ m, d.gate c (w i) (Keys.pad d p i))
  let : CommMonoid (booth T).Line.El := @Palette.instCommMonoidElLine (booth T)
  suffices ∀ m, (∏ i ∈ m, (booth T).lamp (band z.E k.c (std i))
      (dyer z.E T.level k.c k.j (std i))) = g m by
    refine (this _).trans ?_
    dsimp only [g,Torch.y]; standardize; rfl
  intro m
  induction m using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    dsimp only [g,Torch.y]; standardize; simp [Pi.one_def]
  | insert i m h ih =>
    rw [Finset.prod_insert h,ih]
    dsimp only [g,Torch.y]
    standardize
    funext p
    rw [Finset.prod_insert h]
    rfl

theorem mark_play :
    (booth T).play S.s k.fruit.mark =
      T.cold S.s (plain z (Freeze.mark k.c (k.j • T.y))) := by
  have e := valid_mark k.fruit
  rw [←k.mark]
  exact play_cold (T := T) S.live e.1 e.2
