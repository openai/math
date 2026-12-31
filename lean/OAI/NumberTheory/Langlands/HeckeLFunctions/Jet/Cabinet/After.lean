module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Silver
public import OAI.NumberTheory.Langlands.ED.Family
import OAI.NumberTheory.Langlands.ED.Product
import OAI.NumberTheory.Langlands.ED.Horizontal
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Move

/-!
# Exposing a silver tape; overlap with longer ambient tapes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Cabinet

open CategoryTheory.Langlands

open scoped Ac
open ED ArithmeticIntersections Arith
variable [Division] {C : Ac.{0}} [Tensor C] {U : Scope C}
    {R R' : Arith} {P : U.Paint R} {s : Scalar R} {s' : Scalar R'}
    {d e : Type} [Fintype d] [Fintype e]
    {T : Target C} {L : TFun R.B R'.B}
variable {F : AF R.B C} (h : Cabinet P s s' T L) (f : Printer P s T F)

abbrev after (P : U.Paint R) (L : TFun R.B R'.B) (F : AF R.B C) :=
  F.seq (negStock P L).toAF

include h

theorem store (A : C) : brank (negStock P L A) = U.sys.mass A :=
  (h.rank _).trans (bundle_mass P A)

theorem paper : T.Preserves s'.target (negStock P L).toAF where
  linear a X := by
    change L.map (P.F.map _) = _
    rw [h.seat.linear, h.aim.linear]
    rfl
  exact _ _ _ _ _ e := h.aim.exact (h.seat.exact e)

variable {D : Set (Width d)} {A : Diagram d R.B}

theorem origin (a : s.Family D A) :
    s'.Family D (A.post L.toAF) :=
  ⟨h.valid', a.upper, a.pencil.post h.valid'.effective h.aim⟩

include f

theorem printed (a : s.Family D A) (p : Silver A D) :
    s'.Family D (A.post (after P L F)) :=
  ⟨h.valid', a.upper, (f.pencil p a.pencil).post h.valid'.effective h.paper⟩

theorem overlap [PencilExtension.{0}]
    (p : Silver A D)
    {V H : Diagram d R'.B} {E} (v : s'.Family D V) (b : s'.Family E H) (i : D ⊆ E)
    (iv : V.IsoOn (A.post (after P L F)) D)
    (ih : H.IsoOn (A.post L.toAF) D) :
    euler brank D V = euler bdeg E H := by
  apply v.isRank.eq_of_eval v.upper b.isDegree.poly
  intro W hw
  rw [b.isDegree.eval (i hw),
    brank_iso (iv.app hw).some, bdeg_iso (ih.app hw).some]
  congr 1
  change bdeg (L (A W)) = brank (negStock P L (F (A W)))
  rw [h.degree, h.store, f.mass, p W hw]

variable {E : Set (Width e)} {B : Diagram e R.B}

theorem print_pair {V : Diagram d C} {G}
    (g : IsBox s.target (tensorBi _) D E (V.post P.F.toAF) B G)
    (p : Silver G (joint D E)) :
    IsBox s'.target (tensorBi _) D E
      (V.post (negStock P L).toAF) (B.post (after P L F)) (G.post (after P L F)) := by
  let Q := ((tensorBi R.B).pre P.F.toAF (AF.id _)).post F
  have i : IsBox T Q D E V B (G.post F) := by
    refine ⟨f.pencil p g.pencil, ?_⟩
    apply Splitting.build (fun _ hw _ hv => F.iso (g.splitting.iso hw hv))
    intro W W' M M' hw hw' hm hm' x y
    exact (g.splitting.fits hw hw' hm hm' x y).map F
  obtain ⟨pf⟩ := f.projection
  exact (isBox_pre.mp (i.change pf)).post_tensor h.valid'.effective
    (negStock P L).toSTFun h.paper

variable [PencilExtension.{0}] [Division.Laws] [R.Compatible] [DeviationAPI]

theorem overlap_pair
    {W : Diagram d R'.B} (w : s'.Vertical D W)
    (b : s.Family E B) (p : Silver B E)
    {E'} (b' : s'.Family E' (B.post L.toAF)) (j : E ⊆ E') :
    euler brank (joint D E) (s'.prod D E W (B.post (after P L F))) =
      euler bdeg (joint D E') (s'.prod D E' W (B.post L.toAF)) := by
  obtain ⟨V,t,i⟩ := h.full w
  have a : s.Family D (V.post P.F.toAF) :=
    ⟨h.valid, w.upper, t.post h.valid.effective h.seat⟩
  have g := a.isBox b
  have r := silver_box h.valid a.upper b.upper (fun _ _ => h.wire _) p g
  have k := h.printed f b p
  have c := w.family h.valid'
  have s := (h.print_pair f g r).congr i (.refl ..)
  have t := (g.post_tensor h.valid'.effective L.toSTFun h.aim).congr i (.refl ..)
  apply h.overlap f r (c.prod k) (c.prod b') (joint_mono (Set.Subset.refl _) j)
  · exact (c.isBox k).unique s h.valid'.effective a.pencil.domain b.pencil.domain
  · exact ((c.isBox b').mono a.pencil.domain b.pencil.domain (Set.Subset.refl _) j).unique
      t h.valid'.effective a.pencil.domain b.pencil.domain

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Cabinet
