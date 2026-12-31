module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Signal.Pennant

/-! Lifting post pulses. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Code Matrix
open scoped Ac Space
set_option autoImplicit false

namespace Signal

variable [Division] [TorsionData] [Phases] [UnaryLaws] [TorsionLaws] [PhaseLaws]


variable {C : Ac.{0}} [Space C] [Abel C] [Measured C] {X Y : C}


namespace Pennant

omit [Measured C] [Abel C]
variable (p : Pennant X Y)

@[instance_reducible] def redTile : Tile Probe Y := ⟨lo,p.g⟩
@[instance_reducible] def greenTile : Tile Probe Y := ⟨hi,p.g⟩

def transmit (z : Probe) {d : ℤ} (f : Bool → Word d) (s : P) : Mor Y X :=
  ∑ i, p.g.move (hi.adr z s) (fun r => (f i r).val s) ≫ₐ p.on.incl i

variable {z : Probe} {d : ℤ} (h : z.1 + z.2 = 1)
include h

omit [TorsionLaws] in
lemma transmit_lo (w : (lo.track z d 0).Seed) :
    ∃ f : Bool → Word d, ∀ s, p.transmit z f s = p.redTile.act w s ≫ₐ p.enter := by
  choose f he using lo_word h w
  refine ⟨f, fun s => ?_⟩
  let u := hi.adr z s
  rw [transmit,enter,insert,Mor.seq_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Mor.seq_assoc]
  congr 1
  change _ = (p.g.mark _ ≫ₐ p.g.shift u) ≫ₐ _
  rw [Mor.seq_assoc,Grid.shift_mark,← Mor.seq_assoc,Grid.mark_mark]
  exact congrArg (p.g.move u) (funext fun r => he i r s)


lemma transmit_hi (hd : 2 < d) (w : (hi.track z d 0).Seed) :
    ∃ f : Bool → Word d, ∀ s, p.transmit z f s ≫ₐ p.leave = p.greenTile.act w s := by
  obtain ⟨f,he⟩ := hi_word h hd w
  refine ⟨f, fun s => ?_⟩
  simp only [transmit,Mor.sum_seq,Mor.seq_assoc,leave,p.read_in,Grid.move,
    Grid.shift_mark]
  simp only [← Mor.seq_assoc,Grid.mark_mark,← Mor.sum_seq,← map_sum]
  exact congrArg (p.g.move (hi.adr z s)) (funext fun r => by
    simpa only [Finset.sum_apply] using! he r s)


omit h [UnaryLaws] [TorsionLaws]

lemma expand {ι : Type} [Fintype ι] (e : Module.Basis ι K0 (code d 0))
    (act : ι → P → Mor X X)
    (he : ∀ i j s, p.on.incl i ≫ₐ act j s =
      (e j).val s • p.g.shift (hi.adr z s) ≫ₐ p.on.incl i)
    (f : Bool → Word d) :
    ∃ c : ι → Mor Y X, ∀ s, p.transmit z f s = ∑ j, c j ≫ₐ act j s := by
  let q i j r := e.repr (f i r) j
  refine ⟨fun j => ∑ i, p.g.mark (q i j) ≫ₐ p.on.incl i,fun s => ?_⟩
  simp only [Mor.sum_seq,Mor.seq_assoc,he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)

  have hf : (fun r => (f i r).val s) = ∑ j, (e j).val s • q i j := by
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,mul_comm _ (q i _ r)]
    simpa [-Module.Basis.sum_repr,Finset.sum_apply] using! congrFun (congrArg Subtype.val (e.sum_repr (f i r)).symm) s
  rw [Grid.move,hf]
  simp [Mor.sum_seq]

end Pennant

end Signal

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
