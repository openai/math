module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Line
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Bridge.Board
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Duty

/-!
# Buoy match consequences

To glue widened low-chamber recipes from the ridge rule,
we are given exact earnings on just one side.
A baulk lets us compare cuts (and hence earnings) at
selected batch pairs with arbitrary mass at a prescribed fare.
Switching then gives earnings everywhere; the matching can now
propagate with only neutral (not Hardy) paths from pins,
giving a full crossing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

open Stereo

namespace Bridge

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}
variable {q : Qty} {w : I → Qty} {d : I → Marker} {c : ℝ}
variable {a : Batch x.M.N} {b : Batch y.M.N}
variable {a' : Batch x.M.N} {b' : Batch y.M.N}
variable {B : Bight x y} (G : Bridge B) (X : Geo x) (Y : Geo y)

variable {r : Chest x Z} {r' : Chest y Z}
variable {W W' : Qty → Prop}


variable [GeneralizedBooleanAlgebra Z]
include G X Y

theorem pass_of_baulk (m : Moored x) (L : Live x.hedge.st r W) (R : Live y.hedge.st r' W)
    (k : Baulk B W r r') : B.Pass W r r' := by
  refine Board.pass X (G.board_of_buoy X Y m L R ?_)
  intro t v wh
  obtain ⟨c,u⟩ := X.float v
  obtain ⟨a,b,i,h,⟨_,g,j,_,g'⟩,p,s⟩ := k t v wh u
  have e : Skiff x t.fare c a (t.batch x) j.symm :=
    .edge ⟨_,_,h⟩ ⟨_,_,u⟩
      ⟨⟨_,_,_,_,h,u,.of_forall fun _ => le_rfl⟩,g,g'⟩
  obtain ⟨_,_,q⟩ := G.full (X.buoySound v)
  obtain ⟨_,f,zap⟩ := G.skiff X Y e (G.has (X.sound h) p) q
  refine ⟨_,_,q,fun z => ?_⟩
  have w := (s z).push G.left.exact G.right.exact zap
  rwa [L.skiff wh e, R.skiff wh f] at w

private lemma earns_iff (k : Baulk B W r r') (wh : White x q) (wd : W q) (pos : 0 < c) :
    ∃ a b, Carrier x q c a ∧ Carrier y q (c * X.rate Y q) b ∧
      ∀ f, (Revenue (r.k q a) f ↔ Revenue (r'.k q b) f) := by
  obtain ⟨_,pool⟩ := X.stores
  obtain ⟨t,rfl,_,v,u⟩ := pool q wh c pos
  obtain ⟨a,b,_,h,_,p,s⟩ := k t v wd u
  exact ⟨a,b,⟨_,_,h⟩,⟨_,_,G.ship X Y h (G.has (X.sound h) p)⟩,
    fun _ => revenue_paints G.left G.right s⟩

variable {t : Twin}

omit G Y in
private lemma live (punt : Punt x)
    (send : Ridge.Sends x.hedge.st W r)
    (swap : Switching x.hedge.st t r W)
    (fee : Qty → Z → ℝ)
    (ct : ∀ z, ContinuousOn (fun q => fee q z) {q | W q})
    (earn : ∀ q, W q → ∀ c, 0 < c →
      ∃ a, Carrier x q c a ∧ Revenue (r.k q a) (fun z => c * fee q z)) :
    Live x.hedge.st r W := by
  refine ⟨fee,⟨?_,send⟩,ct⟩
  intro q _ _ _ c wd u
  have nn : 0 ≤ c := by
    refine nonneg_of_mul_nonneg_left ?_ (X.pos u.white)
    rw [← X.worth.price u]
    apply (len _).nonneg
  rcases eq_or_lt_of_le nn with e | pos
  · subst c
    simp only [zero_mul]
    exact revenue_vanish ((X.worth.price u).trans (zero_mul _))
  obtain ⟨_,⟨_,_,h⟩,e⟩ := earn q wd c pos
  obtain ⟨i,w⟩ := punt h u
  rw [← funext (swap wd h u (Current.mono id (fun _ s => X.cal.tandem s _ _) w))]
  exact (revenue_push i).mp e

theorem live_left_of_baulk (k : Baulk B W r r')
    (white : ∀ q, W q → White x q)
    (punt : Punt x)
    (send : Ridge.Sends x.hedge.st W r)
    (swap : Switching x.hedge.st t r W)
    (R : Live y.hedge.st r' W) : Live x.hedge.st r W := by
  obtain ⟨fee,R,ct⟩ := R
  refine live X punt send swap (fun q z => X.rate Y q * fee q z) (fun z => ?_) ?_
  · exact (X.continuous.continuousOn.div Y.continuous.continuousOn
      (fun q w => (Y.pos (G.follow.white (white q w))).ne')).mul (ct z)
  intro q wd c pos
  obtain ⟨_,_,a,⟨_,_,b⟩,e⟩ := G.earns_iff X Y k (white q wd) wd pos
  simp only [← mul_assoc]
  exact ⟨_,a,(e _).mpr (R.earns wd b)⟩

theorem live_right_of_baulk (k : Baulk B W r r')
    (white : ∀ q, W q → White x q)
    (punt : Punt y)
    (send : Ridge.Sends y.hedge.st W r')
    (swap : Switching y.hedge.st t r' W)
    (L : Live x.hedge.st r W) : Live y.hedge.st r' W := by
  obtain ⟨fee,L,ct⟩ := L
  refine live Y punt send swap (fun q z => (X.rate Y q)⁻¹ * fee q z) (fun z => ?_) ?_
  · have cont : ContinuousOn (X.rate Y) {q | W q} :=
      X.continuous.continuousOn.div Y.continuous.continuousOn
        (fun q w => (Y.pos (G.follow.white (white q w))).ne')
    exact (cont.inv₀ (fun q w => (G.rate_pos X Y (white q w)).ne')).mul (ct z)
  intro q wd c pos
  have rpos := G.rate_pos X Y (white q wd)
  obtain ⟨_,_,⟨_,_,a⟩,b,e⟩ :=
    G.earns_iff X Y k (white q wd) wd (mul_pos pos (inv_pos.mpr rpos))
  rw [inv_mul_cancel_right₀ rpos.ne'] at b
  simp only [← mul_assoc]
  exact ⟨_,b,(e _).mp (L.earns wd a)⟩

end Bridge

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
