module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pennant.PennantStage
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.LiftArrows
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedCovers

/-!
# Stage lift and move for maps
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pennant

open ArithmeticIntersections
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {X Y : Pennant P L G} {l : t.Label G}
variable {S : HStage R} {f : Profile G}

namespace Ready

variable (hx : X.Ready S l f)
include hx

theorem cmp_iso (w) : (X.slotCmp S w f).IsIso :=
  hx.stage.valid.compare_iso (hx.ok _)

theorem use {p} (hp : p ∈ t.uses) : p ∈ X.tape.uses :=
  hx.uses.symm ▸ hp

theorem some_prime : t.uses.Nonempty :=
  hx.uses ▸ hx.ambient.valid.infinite.nonempty

theorem move_iso {T : HStage R} {m : Arith.BasedTMap S.F T.F} {g}
    (hy : X.Ready T l g) (mv : X.Moves S T m f g) (w) :
    (X.slotMove S T m w f g).IsIso :=
  mv.move.iso (hx.ok _) (hy.ok _)

variable {T : HStage R} {m : Arith.BasedTMap S.F T.F} {g}

theorem covers_move_eval (hy : X.Ready T l g) (mv : X.Moves S T m f g)
    {w} (hw : 0 ≤ w + X.shift) (n : WireClass.all.OK (X.T w)) :
    m.c.Covers (m.ciso n.inN).hom (X.slotMove S T m w f g)
      (S.eval X.label _ _ n) (T.eval X.label _ _ n) where
  src := (m.ciso _).hom_isIso
  tgt := hx.move_iso hy mv w
  eq := mv.move.eval n (hx.ok _) (hy.ok _) hw

theorem covers_move_rad (hy : X.Ready T l g) (mv : X.Moves S T m f g)
    {p u w} (hp : p ∈ t.uses) (huw : u ≤ w) :
    m.c.Covers (X.slotMove S T m u f g) (X.slotMove S T m w f g)
      ((S.slots X.label).rad p _ _ f) ((T.slots X.label).rad p _ _ g) where
  src := hx.move_iso hy mv u
  tgt := hx.move_iso hy mv w
  eq := mv.move.rad (hx.ok _) (hy.ok _) (hx.use hp) (by gcongr)

end Ready

omit [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [R.NeutralTensor] in

theorem exists_large (X Y : Pennant P L G) (u r : ℝ) :
    ∃ w, u ≤ w ∧ 0 < w + X.shift ∧ 0 < w + Y.shift ∧ r < w + X.shift := by
  obtain ⟨w,h⟩ := exists_gt (max (max u (-X.shift)) (max (-Y.shift) (r-X.shift)))
  simp only [max_lt_iff] at h
  rcases h with ⟨⟨_,_⟩,_,_⟩
  exact ⟨w, by linarith, by linarith, by linarith, by linarith⟩

namespace Map.Valid

variable {a : X.Map Y}
variable (ha : a.Valid l) (hx : X.Ready S l f) (hy : Y.Ready S l f)
include ha hx hy

theorem covers (u) : S.realize.c.Covers (X.slotCmp S u f) (Y.slotCmp S u f)
    (a.slotH S u f) (a.slot u f) := by
  obtain ⟨p,hp⟩ := hx.some_prime
  obtain ⟨w,huw,hw,hw',hb⟩ := X.exists_large Y u f.mass
  apply AF.Liftable.covers
  apply HStage.liftable_of_rad hy.ambient hx.stage hy.stage (hx.ok _) (hy.ok _)
    (hx.use hp) (hy.use hp) (by gcongr) (by gcongr) (ha.rad hp huw hx.slotOK).symm
  exact HStage.liftable_of_eval hx.ambient hx.stage hy.stage (hx.ok _) (hy.ok _)
    hb hw'.le (hx.neutral hw.le) (hy.neutral hw'.le) _ (ha.eval hw hw' hx.slotOK)

theorem radH {p u w} (hp : p ∈ t.uses) (huw : u ≤ w) :
    (S.slots X.label).rad p _ _ f ≫ₐ a.slotH S w f =
      a.slotH S u f ≫ₐ (S.slots Y.label).rad p _ _ f :=
  ((hx.stage.covers_rad (hx.ok _) (hx.use hp) (by gcongr)).seq (ha.covers hx hy w)).congr
    ((ha.covers hx hy u).seq (hy.stage.covers_rad (hy.ok _) (hy.use hp) (by gcongr)))
    S.faithful (ha.rad hp huw hx.slotOK)

theorem evalH {w} (hw : 0 < w + X.shift) (hw' : 0 < w + Y.shift)
    (n : WireClass.all.OK (X.T w)) (n' : WireClass.all.OK (Y.T w)) :
    S.eval X.label _ _ n ≫ₐ a.slotH S w f =
      S.H.obj.map (S.F.map (a.tape w : Mor n.inN n'.inN)) ≫ₐ S.eval Y.label _ _ n' :=
  ((hx.stage.covers_eval (hx.ok _) hw.le n).seq (ha.covers hx hy w)).congr
    ((S.covers_wire (X := n.inN) (Y := n'.inN) (a.tape w : Mor n.inN n'.inN)).seq
      (hy.stage.covers_eval (hy.ok _) hw'.le n'))
    S.faithful (ha.eval hw hw' hx.slotOK)

theorem resH {g} (hx' : X.Ready S l g) (hy' : Y.Ready S l g)
    (hle : g ≤ f) (w) :
    (S.slots X.label).res _ f g ≫ₐ a.slotH S w g =
      a.slotH S w f ≫ₐ (S.slots Y.label).res _ f g :=
  ((hx.stage.covers_res ⟨hx'.ok _, hx.ok _, hle⟩).seq (ha.covers hx' hy' w)).congr
    ((ha.covers hx hy w).seq (hy.stage.covers_res ⟨hy'.ok _, hy.ok _, hle⟩))
    S.faithful (ha.res w hx.slotOK hx'.slotOK hle)

theorem covers_move {T : HStage R} {m : Arith.BasedTMap S.F T.F} {g}
    (hx' : X.Ready T l g) (hy' : Y.Ready T l g)
    (mx : X.Moves S T m f g) (my : Y.Moves S T m f g) (u) :
    m.c.Covers (X.slotMove S T m u f g) (Y.slotMove S T m u f g)
      (a.slotH S u f) (a.slotH T u g) := by
  obtain ⟨p,hp⟩ := hx.some_prime
  obtain ⟨w,huw,hw,hw',hb⟩ := X.exists_large Y u g.mass
  apply AF.Covers.of_post _ (hy.covers_move_rad hy' my hp huw)
    (hy'.stage.valid.rad_monic (hy.use hp) (hy'.ok _) (by gcongr))
  rw [← ha.radH hx hy hp huw, ← ha.radH hx' hy' hp huw]
  apply (hx.covers_move_rad hx' mx hp huw).seq
  have n : WireClass.all.OK (X.T w) := hx.neutral hw.le
  have n' : WireClass.all.OK (Y.T w) := hy.neutral hw'.le
  apply AF.Covers.of_pre _ (hx.covers_move_eval hx' mx hw.le n)
    (hx'.stage.eval_epic hx.ambient (hx'.ok _) hb n)
  rw [ha.evalH hx hy hw hw' n n', ha.evalH hx' hy' hw hw' n n']
  exact (m.covers_wire (X := n.inN) (Y := n'.inN) (a.tape w)).seq
    (hy.covers_move_eval hy' my hw'.le n')

end Map.Valid
end OAI.NumberTheory.Langlands.FundamentalCurve.Pennant
