module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Star
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Wh
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Recover.Stride
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Rise

/-!
# Movement of record arrows along a shining emission

First for seeds whose auxiliary is chosen from the common wires (the
"core" inventory). Both here and for general seeds later, we keep a
single isomorphism for the seed on the bare side and show that it
simultaneously works for all yaws. So the movement result refers to
the arrows themselves; we will derive a charge-gap identity from it
rather than assuming that charges determine the arrows.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel
open _root_.CategoryTheory DG Emission

set_option backward.isDefEq.lazyProjDelta false

namespace Jump
open PIT Lab Supply XP

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T}
  {b : U.Branch V} {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
  {F : Face} {a : ℚ} {m : S.Records} {n : T.Records}
  {k : Shift x b y} {t : Narrow x} {u : Narrow y} {r : ℝ}
  {c : Seal.Mode}

abbrev Items (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) :=
  ((x.lot U F m).core.seeds F.plainHead.eff).Obj

abbrev unpack (w : Items x U F m) : (x.scene U F m).seed.Obj :=
  ((x.lot U F m).take F.plainHead.eff).obj w

@[expose] def Moves (k : Shift x b y) (t : Narrow x) (u : Narrow y)
    (a : ℚ) (c : Seal.Mode)
    (w : (x.scene U F m).seed.Obj) (w' : (y.scene V F n).seed.Obj) : Prop :=
  let d := (bareDepot K c).emit k F m n
  ∃ i : d.h.obj (((x.scene U F m).gen c).obj w) ≅ ((y.scene V F n).gen c).obj w',
    ∀ {z : Seal.Mode} {v : ℚ} {B} {f : B ⟶ _},
      Wh t U F a m c z w v f →
      Wh u V F a n c z w' v (d.h.map f ≫ i.hom)

variable [BookLaw] [Price.InitialAPI] [SealLaw]
  [Service] [HallLaw] [BareLaw]

theorem via_emits
    (h : Shine k p q s F a t u m n r)
    (emit : ∀ z, Shine.Emits k F a t u m n r z)
    (c : Seal.Mode) (w : Items x U F m) :
    Moves k t u a c (unpack w)
      (unpack ((h.toAir.emits c).admits.vert F.plainHead.eff w)) := by
  have e := h.toAir.emits c
  let sf := e.carries.some
  refine ⟨sf.iso w, ?_⟩
  rintro z v B f ⟨hv,hf⟩
  have L := h.left.valid c z
  have R := h.right.valid c z
  have j := emit z
  refine ⟨hv, Recover.step L.ready (h.toAir.src_dense c).scene
    L.license R.license R.sold e.shows j.shows (e.admits.full _) sf ?_ ?_ hf⟩
  · exact restrict (h := j.admits)
      (e := F.plainHead.eff) (e' := (head F a).eff)
      (R := ((t.scene U F a m).gen z).post
        ((k.projector F m n).emit z (t.screen U F a m) (u.screen V F a n)).h)
      (S := (u.scene V F a n).gen z)
      j.carries.some (relief.reindex 0 (fun _ _ => le_rfl))
  · exact vertical_same j.carries.some w.1 (u := v) (v := 0)
      ⟨show 0 ≤ v - 0 from (sub_zero v).symm ▸ hv⟩

variable [OpenWater] [HarborCore] [Bare.Hand]
    [SwitchgearAPI] [Illumination] [CanvasLaw] [CastLaw] [Test.RFLaw]
    [PairMintLaw] [Forge.DialLaw]

theorem shine_moves_core
    (h : Shine k p q s F a t u m n r)
    (c : Seal.Mode) (w : Items x U F m) :
    Moves k t u a c (unpack w)
      (unpack ((h.toAir.emits c).admits.vert F.plainHead.eff w)) := by
  apply via_emits h
  intro z
  have v : (x.lot U F m).Varied :=
    ⟨h.ignited.wide, edge_basic _ _ _ h.left.choose_spec.age.scenery⟩
  exact h.emits z ((h.left.fertile z).dense v)

end Jump
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
