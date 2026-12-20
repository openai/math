/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Shop
public import OAI.NumberTheory.RankCircuits.Harp.Hear
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Meter

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Tally Arena Dynamo Harp Harp.Pool Harp.Arc ScaleSeq
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]
variable {I A : NSA.Obj.{0}} {g : Scale}
  {P : Pool z.E I} {X : z.Z.Pt}
  {a : QPack z.E I A}
variable {w : ℝˢ} {D : topS.R}

open Pattern IPred
variable {z} [topS.Small A]

lemma Bid.meter (e : z.Bid g P X w a D) :
    Nonempty (Loss.Meter g z.sounds X (fun i => z.plunk P (a i))
      (fun i => z.width w (a i)) D) := by
  have := ipred_small e.small
  have : heightS.Small (Selection A) := small_tab e.small trial_mod
  obtain ⟨l,ll,h⟩ := Legal.choose_max (f:=fun s o => (z.cartHaul P X a s o).tr)
    (by legal) (by legal)
  refine ⟨{
    le := by trop only [e.price]
    positive := fun i => by rtrop only [e.price,(e.clear i).fine,(e.clear i).literal]
    legal_w := by legal
    size := e.total
    score := fun s => ((z.cartHaul P X a s (l s)).tr - X.tr) / topS.res w
    legal_score := by simp only [div_eq_mul_inv]; legal
    zero := by rw [cartHaul,rake_empty,sub_self,zero_div]
    one := fun _ => e.cartHaul_one _ _
    bound := fun _ => e.cartHaul_bound _ _
    step := ?_
  }⟩
  intro s i hi Y n r
  let W := z.cartHaul P X a s (l s)
  let V := z.cartHaul P X a (plus i s) (l (plus i s))
  apply z.margin e.price (e.clear i) e.stage r.mod
    (fun _ h => r.le (n.trans h)) (Y:=W) (z.le_rake s) (e.cartHaul_mod s _)
  intro b lt
  obtain ⟨l',el⟩ := z.cartHaul_more P X a (l s) hi b lt
  change (z.cartHaul P X a s (l s) ⊔ _).tr ≤ W.tr + z.length (a i) *
    (((V.tr - X.tr) / topS.res w - (W.tr - X.tr) / topS.res w) / z.width w (a i))
  rw [← el, z.width_eq (e.clear i) e.price]
  apply (h _ l').trans_eq
  have nw : topS.res w ≠ 0 := by rtrop only [e.price]
  have nq : z.length (a i) ≠ 0 := by rtrop only [e.price,(e.clear i).fine,(e.clear i).literal]
  change V.tr = _
  field_simp
  ring

lemma Bid.lower (e : z.Bid g P X w a D) (play : z.Playing g P X a) :
    Scale.sum (fun i => z.width w (a i) * z.plunk P (a i) X) ≤ₐ[g.v] D :=
  let ⟨m⟩ := e.meter
  m.lower (by legal) play

end OAI.NumberTheory.RankCircuits.Archive
