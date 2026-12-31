module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Gauge
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.IsoAbove.IsoTop

/-!
# The geometric hull of a market. No actions or normality.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Brooke

variable {R : Roster} {S : Shape R}

/-- Test over the layer with chosen special pullback square. -/
structure Hull (O : Layer S) where
  X : Space R.k
  F : Space R.k
  base : X ⟶ O.space
  sp : F ⟶ O.sp
  i : F ⟶ X
  pb : IsPullback sp i O.spIncl base

abbrev hull (O : Layer S) : Hull O :=
  ⟨_, _, 𝟙 _, 𝟙 _, O.spIncl, .id_horiz _⟩

namespace Hull

variable {O : Layer S}

structure GoodSize (A : Hull O) (d : ℤ) : Prop where
  layer : O.Valid
  charted : Charted A.X
  special : DimLE A.F d

lemma tick_pb (A : Hull O) : IsPullback (toPt _) A.i R.origin (A.base ≫ O.t) :=
  A.pb.paste_horiz (fibre_pb O)

/-- Generic region. -/
abbrev generic (A : Hull O) := ptMap A.base ⁻¹' O.generic

lemma open_generic (A : Hull O) [Bay R] : IsOpen A.generic :=
  (Bay.generic.preimage (continuous_ptMap _)).preimage (continuous_ptMap _)

lemma generic_eq {A B : Hull O} {f : A.X ⟶ B.X} (e : f ≫ B.base = A.base) :
    A.generic = ptMap f ⁻¹' B.generic := by
  unfold generic
  rw [← e]
  ext x
  simp only [Set.mem_preimage, ptMap_comp]

variable [Sound R] [ChartDimAPI R.k] [NeZero O.level]

namespace GoodSize

open Langlands

variable {A : Hull O} {d : ℤ} (h : A.GoodSize d)
include h

lemma fibre : Charted A.F :=
  (sp_charted h.layer).pullback h.charted h.layer.charted A.pb

lemma small {x : A.X.Pt} (hx : x ∉ A.generic) :
    (dimCl x : WithBot ℕ∞) ≤ dimBound d := by
  change ¬ ptMap O.t (ptMap A.base x) ∉ Set.range (ptMap R.origin) at hx
  rw [← ptMap_comp] at hx
  obtain ⟨p,hp⟩ := not_not.mp hx
  obtain ⟨y,_,rfl⟩ := A.tick_pb.exists_pt p x hp
  exact (WithBot.coe_le_coe.mpr (h.fibre.dimCl_map_le h.charted A.i y)).trans
    (dim_le_iff.mp h.special y)

lemma top (x : A.X.Pt) (hd : HasDim x (d+1)) : x ∈ A.generic := by
  by_contra hx
  have he := h.small hx
  cases d with
  | ofNat d =>
    rw [show (Int.ofNat d) + 1 = ((d+1:ℕ):ℤ) from rfl, hasDim_natCast] at hd
    rw [hd] at he
    exact (Nat.not_succ_le_self d) (Nat.cast_le.mp (WithBot.coe_le_coe.mp he))
  | negSucc d => exact WithBot.coe_ne_bot (le_bot_iff.mp he)

variable {B : Hull O} {f : A.X ⟶ B.X}

lemma dim (hb : B.GoodSize d) (e : f ≫ B.base = A.base)
    (hf : IsoAbove f B.generic) (db : DimLE B.X (d+1)) : DimLE A.X (d+1) := by
  apply dim_le_iff.mpr
  intro x
  by_cases hx : x ∈ A.generic
  · rw [generic_eq e] at hx
    rw [← hf.dimCl_at B.open_generic h.charted hb.charted x hx]
    exact dim_le_iff.mp db _
  · exact (h.small hx).trans (dimBound_mono (by omega))

variable [BM (Space R.k)] [Biv (Space R.k)] [ChartChow R.k] [ECyAPI R.k]

lemma push_top (hb : B.GoodSize d) (e : f ≫ B.base = A.base)
    (hp : PQPProper f) (hf : IsoAbove f B.generic) (db : DimLE B.X (d+1)) :
    Function.Bijective (ECy.push f (n := d+1)) ∧
      ∀ z : ECy A.X (d+1), (ECy.push f z).Effective → z.Effective :=
  hf.push_top B.open_generic h.charted hb.charted hp (h.dim hb e hf db) db
    (fun x hd => show x ∈ ptMap f ⁻¹' B.generic by rw [← generic_eq e]; exact h.top x hd) hb.top

end GoodSize

end Hull
namespace Hull

variable {O : Layer S} {A B : Hull O}
lemma rep (A : Hull O) [Bay R] [ChartDimAPI R.k] : PQPRep A.i :=
  ((PerfectQP.pt R.p).rep Bay.line.charted R.origin).base A.tick_pb

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

abbrev op (A : Hull O) : Op A.i := (tick R).base A.tick_pb

lemma degree (A : Hull O) [Gauge R] (d : ℤ) :
    A.op.HasDegree ((d+1)-d) := by
  rw [show d+1-d = 1 by omega]
  exact Gauge.tick_degree.base _

lemma op_base_tick {O' : Layer S} {C : Hull O'} {f : C.X ⟶ B.X} {g : C.F ⟶ B.F}
    (s : IsPullback g C.i B.i f)
    (e : f ≫ B.base ≫ O.t = C.base ≫ O'.t) :
    B.op.base s = C.op := by
  rw [op,Op.base_base]
  simp only [e]
  rfl

variable [ChartChow R.k]

abbrev dry (A : Hull O) (d : ℤ) (z : ECy A.X (d+1)) : ECy A.F d :=
  ECy.cap A.op d z

variable [Gauge R] [Sound R] [ChartDimAPI R.k] [ECyAPI R.k] [NeZero O.level]

lemma push_dry {f : A.X ⟶ B.X} {g : A.F ⟶ B.F} {d : ℤ}
    (ha : A.GoodSize d) (hb : B.GoodSize d)
    (hp : PQPProper f) (e : f ≫ B.base = A.base)
    (layer : g ≫ B.sp = A.sp) (e' : g ≫ B.i = A.i ≫ f)
    (z : ECy A.X (d+1)) :
    PQPProper g ∧ ECy.push g (A.dry d z) = B.dry d (ECy.push f z) := by
  have s : IsPullback g A.i B.i f :=
    .of_right (by rw [layer,e]; exact A.pb) e' B.pb
  refine ⟨hp.base s.flip, ?_⟩
  symm
  rw [dry, ECy.cap_push hb.charted hb.fibre ha.charted ha.fibre B.rep
    hb.special ha.special (B.degree d) hp s, op_base_tick s (by rw [← Category.assoc,e])]

end Hull
end Brooke
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
