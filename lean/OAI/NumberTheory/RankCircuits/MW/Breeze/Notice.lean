/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Breeze.Rack
public import OAI.NumberTheory.RankCircuits.MW.Palette.Anchor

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


open Rotor Tariff

theorem observer_of {C : Cabinet} {S : Stage C.z} (x : C.Loop) (L : C.z.mat)
    (h : C.z.Cheap L) (c : ∀ u, L * C.mat u = C.mat u * L) :
    Observer S x (C.z.ver S.s L) := by
  intro f t nt mt _ sign
  have m : C.u.Mod ((post C.E t).posD.deg / C.n) := by
    rw [posD_eq (post_nn _ nt),post_eq,deg_add,deg_arch,add_div]
    trop [C.post_zero_tiny]
  have clear := sign.clear m
  have g : C.z.Cheap (C.mat (C.draw x f)) := by trop
  unfold Commute SemiconjBy
  rw [listen_ver S.live (sign.quiet m) g]
  refine (C.z.ver_mul S.live h g).symm.trans ?_
  rw [c]
  exact C.z.ver_mul S.live g h

theorem watch {ι : Type} [Fintype ι] (P : Palette R ι)
    (L : z.k.mat z.Spect z.Spect) (h : z.main.Cheap (z.k.strand (Rest z) L)) :
    P.Watch (z.main.ver S.s (z.k.strand (Rest z) L)) := by
  intro i
  refine observer_of (C := booth T) (S := S) _ _ h (fun u => ?_)
  rw [booth_matrix T]
  exact (NF.ditto_comm (k:=z.k) (T.keys.mat u) L).symm
