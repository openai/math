module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Wallet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Warmth

/-! # A reserve priced by a single coin -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City.{u} S σ T} {i j : C.Site}

def Seed (m : Prop) (i : C.Site) (L : ELine i.Q.gd) :=
  Bright i L ∧ Fits (pocket m i) L

def Reserve (m : Prop) (i : C.Site) (D : i.Q.Pixel) (L : ELine i.Q.gd) :=
  Bright i L ∧ ∃ x ∈ pocket m i, ∃ d,
    i.Q.extent d ⊆ D.set ∧ i.Q.H (x - i.Q.v d) = EPicR.cls L

variable [Finite σ] [C.Flourishes]
  {m : Prop} {D : i.Q.Pixel} {D' : j.Q.Pixel}
  {L : ELine i.Q.gd}

omit [Finite σ] in
lemma Seed.reserve (s : Seed m i L) : Reserve m i D L := by
  obtain ⟨x,p,e⟩ := s.2.elim
  exact ⟨s.1,x,p,0,by simp [i.healthy.extent_zero], by simpa⟩

lemma Seed.warm (f : C.Road i j) (s : Seed m i L) (l : Bright j (L.pull f.ref.map)) :
    Seed m j (L.pull f.ref.map) := ⟨l,s.2.pull f.pocket_pays⟩

namespace Reserve

open LinearAlgebra.Langlands

lemma coin (b : Bright i L) {x} (p : x ∈ pocket m i) {d}
    (a : i.Q.extent d ⊆ D.set) (e : i.Q.H (x - i.Q.v d) = EPicR.cls L) :
    d ∈ coins m i D := by
  refine ⟨a,?_⟩
  intro g
  rw [pocket,ite_eq_left g] at p
  obtain ⟨w,rfl⟩ := p
  exact tender_of_pos (w:=w) (by rwa [e])

lemma fits (h : Reserve m i D L) : Fits (purse m i D) L := by
  obtain ⟨b,x,p,d,a,e⟩ := h
  exact ⟨_, (purse m i D).sub_mem (pocket_le _ _ _ p) (coin_mem (coin b p a e)), e⟩

lemma parts (h : Reserve m i D L) (f : C.Road i j) (a : f.pixel D ≤ D') :
    ∃ x ∈ pocket m j, ∃ d ∈ coins m j D',
      j.Q.H (x - j.Q.v d) = EPicR.cls (L.pull f.ref.map) := by
  obtain ⟨b,x,p,d,l,e⟩ := h
  refine ⟨_,f.pocket_pays p,f.depth d,f.coin a (coin b p l e),?_⟩
  rw [f.v,← map_sub,f.H,e,EPicR.pull_cls]

lemma pull (h : Reserve m i D L) (f : C.Road i j) (a : f.pixel D ≤ D')
    (b : Bright j (L.pull f.ref.map)) : Reserve m j D' (L.pull f.ref.map) :=
  let ⟨_,p,_,l,e⟩ := h.parts f a; ⟨b,_,p,_,l.1,e⟩

omit [Finite σ] [C.Flourishes] in
lemma scale (b : Bright i L) (f : C.Road i j) (r : j.Q.Receipt)
    (v : f.ref.Virtue (j.Q.costs.eCost r.d)) :
    ∃ n : ℕ, Bright j (((L.pull f.ref.map).pow n).mul r.stamp.L) := by
  obtain ⟨ε,p,e⟩ := v b
  let x := EPicR.pull f.ref.map (EPicR.cls L)
  have w : x ∈ j.Q.gd.weak := GD.weak_pull _ (GD.positive_weak b)
  obtain ⟨n,s⟩ := exists_nat_gt ε⁻¹
  use n
  have t := PointedCone.add_mem_algInterior
    (j.Q.gd.positive.smul_mem (inv_pos.mpr p) e)
    (j.Q.gd.weak.smul_mem (sub_nonneg.mpr s.le) w)
  rw [smul_sub,inv_smul_smul₀ p.ne',sub_add_eq_add_sub,← add_smul,
      add_sub_cancel, Nat.cast_smul_eq_nsmul] at t
  rw [← neg_neg (j.Q.M.cl _), ← r.cl,sub_neg_eq_add, EPicR.pull_cls] at t
  simpa [Bright,EPicR.cls] using t

/-- Given a bright line at a reserve price (a pocket price minus a single
coin on D), we may move and pay for the next receipt on the pulled pixel
(or on a larger D'). We get positivity at a new price (of the same form!)
using Virtue. Consequently our purse also covers the
fee direction v of the receipt itself, by subtraction using the old coin. -/
lemma redeem (h : Reserve m i D L) (f : C.Road i j) (a : f.pixel D ≤ D')
    (r : j.Q.Receipt) (s : j.Q.extent r.d ⊆ D'.set)
    (v : f.ref.Virtue (j.Q.costs.eCost r.d)) :
    (∃ M, Reserve m j D' M) ∧ j.Q.v r.d ∈ purse m j D' := by
  obtain ⟨n,c⟩ := scale h.1 f r v
  let X := (L.pull f.ref.map).pow n
  obtain ⟨x,p,d,l,e⟩ := h.parts f a
  have range : j.Q.extent (n • d + r.d) ⊆ D'.set := by
    rw [j.healthy.extent_add]
    refine Set.union_subset ?_ s
    suffices ∀ k : ℕ, j.Q.extent (k • d) ⊆ D'.set from this _
    intro k
    induction k with
    | zero => simp [j.healthy.extent_zero]
    | succ _ hh => rw [succ_nsmul,j.healthy.extent_add]; exact Set.union_subset hh l.1
  have price : j.Q.H (n • x - j.Q.v (n • d + r.d)) = EPicR.cls (X.mul r.stamp.L) := by
    rw [map_add,map_nsmul,← sub_sub,← nsmul_sub, sub_eq_add_neg,map_add,
      map_nsmul,e]
    have q : j.Q.H (-j.Q.v r.d) = _ := r.wt
    rw [q]
    simp [EPicR.cls,X]
  refine ⟨⟨_,c,n • x,nsmul_mem p n,_,range,price⟩,?_⟩
  have paid := coin_mem (coin c (nsmul_mem p n) range price)
  rw [map_add,map_nsmul] at paid
  convert (purse m j D').sub_mem paid (nsmul_mem (coin_mem l) n) using 1
  abel

end Reserve
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
