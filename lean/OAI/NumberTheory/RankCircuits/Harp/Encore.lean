/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Quote
public import OAI.NumberTheory.RankCircuits.Harp.RepeatCredit
public import OAI.NumberTheory.RankCircuits.Harp.CombineCredit
public import OAI.NumberTheory.RankCircuits.Harp.Circuit
public import OAI.NumberTheory.RankCircuits.Harp.Amplify

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

namespace Archive

open Arena Dynamo Harp
variable (z : Archive) [z.Ukulele]

open Pool
variable {I A B : NSA.Obj.{0}} {g : Scale}
  {P : Pool z.E I} {X : z.Z.Pt}
  {a : QPack z.E I A} {c : A ⟶ᵢ ℝˢ}
  {d : QPack z.E I B} {e : B ⟶ᵢ ℝˢ}

omit [z.Ukulele] in
theorem pegs_clear (r : P.ConcertPitch g) (i) :
    P.Clear g (P.pegs i) := by
  rw [pegs_apply]
  exact ⟨r.peg i, by rw [peg_rate]; exact r.literal _⟩

variable {z} [topS.Small A] [topS.Small B] [HFinite A] [HFinite B]

private theorem compare_le (m : z.Stage g X) (r : P.ConcertPitch g) (axes : z.Playing g P X P.pegs)
    (pa : z.Playing g P X a) (ca : P.Bright g a c)
    (pd : z.Playing g P X d) (cd : P.Bright g d e)
    (same : ∀ b i j, P.gram a c b i j =ₐ[g.v] P.gram d e b i j) :
    z.yieldSum P X a c ≤ₐ[g.v] z.yieldSum P X d e := by
  obtain ⟨w,hw,ge,k,l,u,hk,hl,hu,pay⟩ := r.amplify ca.toCombo cd.toCombo same
  have p : BeatPrice g w := by trop
  have := r.small
  have : topS.Small I := r.small.mono r.scope.lt_top
  let f : pins I ⟶ᵢ ℝˢ := iconst _ 0
  have zero i : f i = 0 := by unfold f; standardize; rfl
  have b : P.Combo g P.pegs f :=
    ⟨inferInstance,fun i => by rw [pegs_apply]; exact r.peg _,
      fun i => by rw [zero]; trop,fun i => by rw [zero]⟩
  have clear : P.Bright g P.pegs f := ⟨b,fun i => (z.pegs_clear r i).literal⟩
  have t := axes.credit clear r.scope.lt_top (k:=u) (w:=w) (fun i => by trop only [zero i,hu i])
  rw [show z.yieldSum P X P.pegs f = 0 by simp [yieldSum,zero]] at t
  have lend := pa.credit ca r.scope.lt_top hk
  have o := pd.credit cd r.scope.lt_top hl
  have win := o.bid_union t (lend.debit p) p m pay
  rw [add_zero] at win
  exact lend.lower p win

/-- Query energy gram law, for responsive queries. -/
theorem compare_yield (m : z.Stage g X) (r : P.ConcertPitch g) (axes : z.Playing g P X P.pegs)
    (pa : z.Playing g P X a) (ca : P.Bright g a c)
    (pd : z.Playing g P X d) (cd : P.Bright g d e)
    (same : ∀ b i j, P.gram a c b i j =ₐ[g.v] P.gram d e b i j) :
    z.yieldSum P X a c =ₐ[g.v] z.yieldSum P X d e :=
  (compare_le m r axes pa ca pd cd same).antisymm
    (compare_le m r axes pd cd pa ca fun b i j => (same b i j).symm)

end Archive
end OAI.NumberTheory.RankCircuits
