module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Spread
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Twist
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Freeze

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open Lab Lamp WT Canal _root_.Filter

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R] [Subsingleton R.I]
    {σ τ : Type} [Finite σ] [Finite τ]
    {A : Ordnance S} {r : S.Rotor} {B : Ordnance r.dst}
    {dA : Dial S σ} {dB : Dial r.dst τ}
    {f : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)} {i : R.I} {ι : Type}
    {j a b : ℕ} {u v : List (Step R.n R.E)}

variable [BMLaws (Space R.k)] [CycleAPI R.k] [ChargeAPI R.k] [EAPI R.k] [WK.StackAPI R.k]
    [MarkerAPI R.p R.k R.n R.E]

variable [ClearSky R] [Crossing R.p R.k R.n R.E]

/-- Rotation counterpart. The degree-j EO operations of the actual
representatives through Journey correspond with ratio. Use the same
menu including slices of sector numbers, with offset as specified. -/
theorem rotation (fleet : Fleet S)
    (ma : r.Match A (mate A B))
    (a0 : A.WTReady) (b0 : (mate A B).WTReady) (va : dA.Valid) (vb : dB.Valid)
    (inc : (r.symm.dial dB).Includes dA f)
    (h : (r.wheel i).Ahead u v) (le : v.length + a ≤ b)
    (D : Finset ι)
    (e : ι → (S.profile i).Aux → ℕ) (x : ι → r.dst.Scroll i a)
    {l : Years r.dst a B.floor} {o : Years S b A.floor}
    {c : (daily (mate A B) dB i l).cells} {d : (daily A dA i o).cells}
    (L : (daily (mate A B) dB i l).Recipe j
      (∑ t ∈ D, l.2.1.legend i (e t) (x t)) c)
    (G : (daily A dA i o).Recipe j
      (∑ t ∈ D, o.2.1.legend i (e t)
        ((x t).post (bounded.turned _ _ _ u v h.src h.dst le) rfl)) d)
    {k w} (wk : Witness L k) (ww : Witness G w) :
    ∃ t, ∀ (P : A.D.Batch),
      (∀ i, Row A.D a t (P.V i) (P.plaque i)) →
      (∀ i, Row A.D b t (P.V i) (P.plaque i)) →
    ∀ (K : Finset ℤ) (δ : ℤ),
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ rise : (n : ℕ∞) ≤ m,
      ∀ᶠ Y in atTop, ∀ t : P.I × K, ∃ s : Serving (A.chamber dA) i j Y,
        s.Ratio ((R.p : ℚ)^wordDim v) ∧
        Left (B := B) s L k δ (P := P) t
          (ma.aspect (A.trivial (.plain S m)) rise) (wheel r).dot (wheel r).current
          (r.rollChord A B f) ∧
        Right s G w (δ + (-(v.map Step.charge).sum)) (P := P) t .id := by
  cases fleet
  obtain ⟨t,go⟩ := setup l o
  refine ⟨t,?_⟩
  intro P ra rb K δ
  filter_upwards [go] with n hn
  obtain ⟨_,q,p,ln,rn,rfl,et,_,rfl,_⟩ := hn.exists
  obtain ⟨r₀,any⟩ := eventually_atTop.mp
    ((eventually_ge_atTop p).and (spindles (m := ma) (h := h) (le := le) (q := q) a0 b0 inc))
  obtain ⟨_,ys⟩ := setup r₀ r₀
  filter_upwards [ys] with m ym
  obtain ⟨_,y,_,uy,_,_,_,_,rfl,_⟩ := ym.exists
  obtain ⟨ry,⟨z⟩⟩ := any y uy
  intro rise
  apply eventually_all.mpr
  intro t
  have sh : t.2.val + (δ + (-(v.map Step.charge).sum)) = _ := (add_assoc ..).symm
  rw [et] at ra
  filter_upwards [freeze a0 b0 va vb z ln rn ry et.symm
    (servePiece L wk.1) (servePiece G ww.1)
    (D := D) (e := e) (x := x) wk.2 ww.2 (ra t.1) (rb t.1) sh]
  rintro Y ⟨s,eq,L',G'⟩
  have pass := (Wheelways.passage r h A (mate A B) a0 b0 ma inc).1
  exact ⟨s,eq,
    left (B := mate A B) pass (backlit_wheel ma a0.body rise) (z := wk.1) L',
    right a0.body (m := ww.1) G'⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
