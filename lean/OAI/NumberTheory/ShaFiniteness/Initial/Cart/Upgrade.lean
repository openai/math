module
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Merge
public import OAI.NumberTheory.EllipticRank.Rebase.Upgrade

/-!
# Recover PriceN from mesh prices

As in OAI.NumberTheory.EllipticRank.Rebase.Upgrade: mesh a single representative column,
the whole row then fits at the same mesh point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

open ScaleSeq

namespace Plates

private theorem buyer (z : Params) {n} (A : Fin (n+1) → z.branch)
    (ok : ∀ i, z.OkB (A i)) (ht : ∀ i, z.htB (A i) ≤ 0) :
    ∃ j, ∀ c, z.Buys c (z.booked (A j)) → ∀ i, z.Buys c (z.booked (A i)) := by
  by_cases h : ∀ i, z.booked (A i) = 0
  · exact ⟨0, fun _ _ i => .inl (h i)⟩
  obtain ⟨j,jne⟩ := not_forall.mp h
  refine ⟨j,?_⟩
  intro c b i
  obtain ⟨B,_,d,_,w⟩ := Or.resolve_left b jne
  exact .inr ⟨_, rfl,d,ok i, le_trans (by gcongr; exact (ht i).trans (z.htB_nonneg B)) w⟩

theorem upgradeN (z : Plates true) [Pages z] (G : z.G = SlackS 600000000)
    (sharp : z.sharp = EjS 54) (r : z.roomy = false) (u : z.unit = 1)
    {q n} (net : z.Net q) (sale : MeshSaleN z n q) :
    PriceN z n := by
  intro s x y A hs hm hx hy d ok ht h
  obtain ⟨i,b⟩ := buyer z.toParams A ok ht
  have w : z.Wants s x y (z.booked (A i)) :=
    .inr ⟨_,rfl,d,ok i,by rwa [le_antisymm (ht i) (z.htB_nonneg _),add_zero]⟩
  obtain ⟨j,p,xx,yy,wx,wy,a⟩ := net.fills G sharp r hs hx hy hm w
  let c : Quote := q.ask j
  let B := fun i => z.booked (A i)
  change z.Peer s c.s at p
  change x =ₐ[z.G.v] c.x at xx
  change y =ₐ[z.G.v] c.y at yy
  have hc : z.Live c.s := (net.1 j).1
  change z.Wide c.y at wy
  have qMM : z.MMN s x y B = z.MMN c.s c.x c.y B := by
    refine z.MMN_congr (z.ev_surj hs hy.1 (by trop)) (z.ev_surj hc wy.1 (by trop)) B ?_
    intro k
    rw [z.MM_width hs hx.1 wx.1 hy.1 wy.1 xx yy]
    exact z.MM_peer p wx.1 wy.1 ((b c a k).cheap (net.1 j) wy)
  rw [qMM]
  have gap := sale j wx wy B (b c a)
  rw [u,div_one] at gap
  have same : y*s.nu + z.K0*s.self =ₐ[z.G.v] z.limit c :=
    (yy.mul p.nu (by trop only [hy]) (by trop only [hs])).add (p.self.mul_left (by trop))
  change (z.height (z.MMN c.s c.x c.y B)).val ≤ₐ[Slack 600000000] z.limit c at gap
  rtrop only [gap,same,congrArg Scale.v G,hs,hy]

end Plates
end OAI.NumberTheory.RankCircuits.Square
