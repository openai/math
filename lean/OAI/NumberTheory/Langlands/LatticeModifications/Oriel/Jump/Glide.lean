module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Jump.Wing
public import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Twinkle
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Sliver

/-!
# From core seeds to ordinary seeds

Replace the auxiliary with a unit wire. At the target we again get
an ordinary seed. Twinkling allows arbitrary choices of ordinary seed
at both ends, at the same width.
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

open EyeYear
open scoped Ac

omit [Serre.Available] in
private theorem rank_wire (d : Bench) (f : TFun K d.N) :
    d.rank (f (tUnit K)) = 1 :=
  ((d.iso_iff _ _).mp ⟨d.F.iso f.unit⟩).symm.trans d.rank_unit

variable {w : (x.scene U F m).seed.Obj} {w' : (y.scene V F n).seed.Obj}

private theorem core_pair (h : (k.projector F m n).Admits) (w : (x.scene U F m).seed.Obj) :
    ∃ g : Items x U F m,
      wide w = wide (unpack g) ∧ Ordinary (unpack g) ∧
        Ordinary (unpack (h.vert F.plainHead.eff g)) := by
  refine ⟨(⟨⟨w.1.val.w, w.1.val.width, fun _ => tUnit K⟩, ?_⟩, w.2), rfl,
    ordinary_of_rankOne _ (.of_forall fun i => rank_wire _ ((x i).wires)),
    ordinary_of_rankOne _ (.of_forall fun j => rank_wire _ ((y j).wires))⟩
  exact ⟨w.1.property.usage, w.1.property.width, 1,
    .of_forall fun i => (rank_wire _ ((x i).wires)).le⟩

variable [Atlas] [SnapLaw]

theorem ordinary_iso (h : t.Backed U F a m p s) (hc : c.up)
    {v : (x.scene U F m).seed.Obj}
    (ow : Ordinary w) (ov : Ordinary v) (ew : wide w = wide v) :
    ∃ i : ((x.scene U F m).gen c).obj w ≅ ((x.scene U F m).gen c).obj v,
      ∀ {z l B} {f : B ⟶ _}, Wh t U F a m c z w l f → Wh t U F a m c z v l (f ≫ i.hom) := by
  have table := Atlas.paid h
  obtain ⟨i, hi⟩ := table.twinkle h.choose_spec.age hc ew
    ((rate_one ow).trans (rate_one ov).symm)
  refine ⟨i, ?_⟩
  intro z l B f hf
  obtain ⟨_, _, hg⟩ := table.create hc z v l hf.choose
  exact promote hg (hi hf hg)

variable [BookLaw] [Price.InitialAPI] [SealLaw]
  [Service] [HallLaw] [BareLaw]
variable [OpenWater] [HarborCore] [Bare.Hand]
    [SwitchgearAPI] [Illumination] [CanvasLaw] [CastLaw] [Test.RFLaw]
    [PairMintLaw] [Forge.DialLaw]

theorem shine_moves_some (h : Shine k p q s F a t u m n r)
    (hc : c.up) (ow : Ordinary w) :
    ∃ w' : (y.scene V F n).seed.Obj, Ordinary w' ∧ wide w = wide w' ∧
      Moves k t u a c w w' := by
  obtain ⟨g, ew, og, og'⟩ := core_pair (h.toAir.emits c).admits w
  obtain ⟨i, hi⟩ := ordinary_iso h.left hc ow og ew
  obtain ⟨j, hj⟩ := shine_moves_core h c g
  let d := ((bareDepot K c).emit k F m n).h
  refine ⟨_, og', ew, d.mapIso i ≪≫ j, ?_⟩
  intro z l B f hf
  have hw := hj (hi hf)
  rw [Functor.map_comp, Category.assoc] at hw
  exact hw

theorem shine_moves (h : Shine k p q s F a t u m n r)
    (hc : c.up) (ow : Ordinary w) (ow' : Ordinary w') (ew : wide w = wide w') :
    Moves k t u a c w w' := by
  obtain ⟨v, ov, ev, i, hi⟩ := shine_moves_some h hc ow
  obtain ⟨j, hj⟩ := ordinary_iso h.right hc ov ow' (ev.symm.trans ew)
  refine ⟨i ≪≫ j, ?_⟩
  intro z l B f hf
  have hw := hj (hi hf)
  rw [Category.assoc] at hw
  exact hw

end Jump
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
