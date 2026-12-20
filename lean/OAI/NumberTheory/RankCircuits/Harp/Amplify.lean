/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Combine
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Pool

open EC Igneous NSA Growth

set_option synthInstance.maxSize 4096

variable {E : Env} {I A B : Obj.{0}} {g : Scale} {P : Pool E I}
  {a : QPack E I A} {c : A ⟶ᵢ ℝˢ} {d : QPack E I B} {e : B ⟶ᵢ ℝˢ}

private theorem choose_w (r : P.Ready g) (ha : P.Combo g a c) (hd : P.Combo g d e) :
    ∃ w, Fine E g w ∧ gravel ≤ w ∧ (∀ i, g.Tiny (P.factor w i)) ∧
      (∀ z, g.Tiny (span w (a z))) ∧ (∀ z, g.Tiny (span w (d z))) := by
  have := r.small
  have := ha.small
  have := hd.small
  obtain ⟨u,_,_,bu⟩ := Legal.exists_tiny_bound (f := fun i => P.rate i) (by legal)
    (fun i => (r.fine i).2.1)
  obtain ⟨s,_,_,bs⟩ := Legal.exists_tiny_bound (f := fun z => Query.rate (a z)) (by legal)
    (fun z => (ha.valid z).fine.2.1)
  obtain ⟨t,_,_,bt⟩ := Legal.exists_tiny_bound (f := fun z => Query.rate (d z)) (by legal)
    (fun z => (hd.valid z).fine.2.1)
  have := r.scope
  exact ⟨hsqrt (u+s+t + gravel), by trop, by trop,
    fun i => by trop [r.fine i,bu i], fun z => by trop [bs z], fun z => by trop [bt z]⟩

variable {w : ℝˢ}

private theorem ceil (x y : ℝˢ) (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ (hnceil (x/y) : ℝˢ) * y - x ∧ (hnceil (x/y) : ℝˢ) * y - x ≤ y := by
  standardize with hx hy
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ hy).mp (Nat.le_ceil _)),?_⟩
  have := (Nat.ceil_lt_add_one (div_nonneg hx hy.le)).le
  rw [← sub_le_iff_le_add, le_div_iff₀ hy] at this
  linarith

private theorem choose_counts (ha : P.Combo g a c) (hw : 0 < w)
    (t : ∀ z, g.Tiny (span w (a z))) :
    ∃ k : Counts A, ∀ z, volumes w a k z =ₐ[g.v] c z := by
  have := ha.small
  refine ⟨opack fun z => hnceil (c z / span w (a z)), fun z => ?_⟩
  rw [volumes_apply, opack_apply (A:=A) (B:=fixed ℕ) (by legal)]
  trop only [ceil _ (span w (a z)) (ha.nonneg z) (by trop [(ha.valid z).fine]),t z]

private theorem absorb [HFinite I] [HFinite A] [HFinite B]
    (r : P.Ready g) (hw : 0 < w) (t : ∀ i, g.Tiny (P.factor w i))
    (v : ∀ z, P.Valid g (d z)) {x} (tx : g.Tiny x) (px : 0 < x)
    (step : ∀ z, |span w (d z)| ≤ x)
    (gap : ∀ b i j, P.rawScale w d b i j =ₐ[g.v] P.rawScale w a b i j) :
    ∃ k : Counts (pins I), (∀ p, g.Tiny (volumes w P.pegs k p)) ∧
      Pays (P.lines a) (P.lines (UnionObj.elim d (repeatBy k P.pegs))) := by
  have := r.small
  obtain ⟨u,tu,pu,gap⟩ : ∃ u, g.Tiny u ∧ 0 < u ∧
      ∀ b i j, |P.rawScale w d b i j - P.rawScale w a b i j| ≤ u := by
    obtain ⟨u,h,p,f⟩ := Legal.exists_tiny_bound (G:=g)
      (f:=fun x : Tile ×ᵢ I ×ᵢ I =>
        P.rawScale w d (ifst x) (ifst (isnd x)) (isnd (isnd x)) -
          P.rawScale w a (ifst x) (ifst (isnd x)) (isnd (isnd x))) (by legal)
      (fun _ => gap _ _ _)
    exact ⟨u,h,p,fun b i j => by simpa using f (ipair b (ipair i j))⟩
  let ε := hsqrt (hsqrt (u+x))
  have small : 0 < ε ∧ g.Tiny ε ∧ u ≺ₐ[g.v] ε^2 ∧ x ≺ₐ[g.v] ε^2 := by unfold ε; trop
  obtain ⟨L,lo,hi⟩ : ∃ L : Counts I,
      (∀ i, ε ≤ (L i : ℝˢ) * P.factor w i) ∧ (∀ i, g.Tiny ((L i : ℝˢ) * P.factor w i)) := by
    refine ⟨opack fun i => hnceil (ε / P.factor w i), ?_, ?_⟩ <;> intro i <;>
      rw [opack_apply (A:=I) (B:=fixed ℕ) (by legal)] <;>
      trop only [small,ceil _ (P.factor w i) small.1.le (by trop [r.fine i]),t i]
  refine ⟨onPins (bufferCount L), ?_, P.pack L _ _ ?_ ?_⟩
  · intro p
    rw [volumes_apply,onPins_apply,pegs_apply,span,peg_rate]
    trop only [hi (ifst p),t (ifst p),r.fine (ifst p),r.small.mod,hw]
  · intro b i j
    have h := gap b i j
    rw [rawScale,rawScale,← mul_sub] at h
    trop only [small,h,lo i,lo j]
  · intro b z i
    trop only [small,(v z).mod b i, step z, lo i, (v z).fine,r.fine i,hw]

theorem Ready.amplify [HFinite A] [HFinite B] (r : P.Ready g)
    (ha : P.Combo g a c) (hd : P.Combo g d e)
    (same : ∀ b i j, P.gram a c b i j =ₐ[g.v] P.gram d e b i j) :
    ∃ w, Fine E g w ∧ gravel ≤ w ∧ ∃ (k : Counts A) (l : Counts B) (m : Counts (pins I)),
      (∀ z, volumes w a k z =ₐ[g.v] c z) ∧ (∀ z, volumes w d l z =ₐ[g.v] e z) ∧
      (∀ p, g.Tiny (volumes w P.pegs m p)) ∧
      Pays (P.lines (repeatBy k a))
        (P.lines (UnionObj.elim (repeatBy l d) (repeatBy m P.pegs))) := by
  have := hd.small
  have := ha.small
  obtain ⟨w,hw,gew,t,sa,sd⟩ := choose_w r ha hd
  obtain ⟨k,hk⟩ := choose_counts ha hw.1 sa
  obtain ⟨l,hl⟩ := choose_counts hd hw.1 sd
  have gap b i j : P.rawScale w (repeatBy l d) b i j =ₐ[g.v]
      P.rawScale w (repeatBy k a) b i j := by
    rw [repeat_gram hw.1 hd.valid,repeat_gram hw.1 ha.valid]
    exact (gram_congr hd.small hd.valid hl b i j).trans
      ((gram_congr ha.small ha.valid hk b i j).trans (same b i j)).symm
  have := r.small.finite
  obtain ⟨x,tx,px,step⟩ := Legal.exists_tiny_bound (f:=fun z => span w (d z)) (by legal) sd
  obtain ⟨m,hm,pay⟩ := absorb r hw.1 t (fun z => by rw [repeatBy_apply]; exact hd.valid _)
    tx px (fun z => by rw [repeatBy_apply]; exact step _) gap
  exact ⟨w,hw,gew,k,l,m,hk,hl,hm,pay⟩

end OAI.NumberTheory.RankCircuits.Harp.Pool
