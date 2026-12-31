module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Spray
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flame
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Easel
public import OAI.NumberTheory.Langlands.AG.EStamp.Stamp

/-!
# Wake of a Roll
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll
open AG Space

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {M : Model (Layer.plain S 1) A.T}
  {B : Ordnance r.dst} {l l' m : ℕ}
  (p : r.Roll A M B l l')
  (e : r.Hot → EStamp M.gd)

def tag (v : EStamp M.gd) : EStamp p.spool.special.gd :=
  (v.pull M.gdSp).pull p.back.special.gdMap

abbrev sprit : p.spool.special.space ⟶ S.atlas l := p.spool.special.base

structure Wake (k : S.Fits m l) (k' : r.dst.Fits m l') where
  play (z : r.Hot) : z.Anthem (f := p.sprit) p.spool.special.baseMap p.right (p.tag (e z)) k k'

lemma wake [SageExchange R] (h : p.Lit e) (k : S.Fits m l) (k' : r.dst.Fits m l') :
    Nonempty (p.Wake e k k') :=
  ⟨⟨fun z => (z.anthem p.arch.gate_surj (h.seeded z).payload k k').some⟩⟩

namespace Wake
variable {p e} {k : S.Fits m l} {k' : r.dst.Fits m l'} (w : p.Wake e k k')

def course : p.spool.special.space ⟶ r.piers :=
  pi.lift fun z => (w.play z).map ≫ uGear.core ..

def map : p.spool.special.space ⟶ r.basin k :=
  pb.lift w.course p.sprit <| by
    apply pi.hom_ext; intro z
    change (w.play z).map ≫ uGear.core .. ≫ pair.fst .. =
      p.sprit ≫ r.streams k ≫ pi.π _ z
    rw [streams_slot,(uGear.core_isPullback ..).w, ← Category.assoc, (w.play z).fst]; rfl

lemma base : w.map ≫ pb.snd .. = p.sprit := rfl

lemma scent (z : r.Hot) :
    z.Scent (w.map ≫ pb.fst .. ≫ pi.π _ z)
      ((e z).stamp.pull (p.spool.spIncl ≫ p.back.map)) := by
  rw [← p.back.comm]
  exact (w.play z).scent

end Wake

lemma submerged {e : EStamp M.gd} (h : e.Vertical M.param) :
    (e.stamp.pull p.back.map).sec.zeroSet ⊆ p.spool.param.sec.zeroSet := by
  rw [QC.Sec.zeroSet_eq,QIdeal.Stamp.nonvanishing_sec]
  intro x
  induction x using Pt.inductionField with
  | point K x =>
    rw [Set.mem_compl_iff,QIdeal.mem_good,QC.Sec.zeroSet_field]
    contrapose
    intro ne
    have hx : IsUnit (M.param.val (p.back.map.app x)) := by
      change IsUnit ((Layer.param _ A.T).val ((p.back.map ≫ M.map).app x))
      rw [p.back.over]
      exact (isUnit_iff_ne_zero (G₀ := K)).mpr ne
    change ¬ e.ideal.val (p.back.map.app x) ≤ _
    rw [h _ hx]
    exact fun he => Ideal.IsPrime.ne_top inferInstance (top_unique he)

variable {p e} [NeZero l] {k : S.Fits m l} {k' : r.dst.Fits m l'}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [Crossing R.p R.k R.n R.E]
  [PairProper R.p R.k R.n R.E] [CrossGap R.p R.k R.n R.E]
  [ChartChow R.k] [ChartChowAPI R.k]
  [CycleAPI R.k] [CarrierAPI R.k] [FlatAPI R.k]
  [ChartedAPI R.k] [EulerOnAPI R.k] [EulerAPI R.k] [ChernAPI R.k]

theorem Wake.spray (w : p.Wake e k k')
    (v : p.spool.Reflux) (h : ∀ z, (e z).Vertical M.param) :
    r.Spray p.spool k w.map :=
  r.spray p.spool k v w.base fun z => ⟨_, p.submerged (h z), w.scent z⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll
