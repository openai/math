module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Fleet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Collect
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Tart
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Swivel

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open _root_.Filter Lab Canal WT Lamp

private lemma succ {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p (n+1)) :
    ∀ᶠ n in atTop, p n := by
  obtain ⟨n,h⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨n+1,?_⟩
  rintro (_|k) hk
  · omega
  · exact h k (by omega)

lemma setup {a b d e : ℕ} (l : Years T a d) (u : Years S b e) :
    ∃ t, ∀ᶠ n in atTop, ∀ᶠ m in atTop,
      ∃ q y, l ≤ q ∧ u ≤ y ∧ y.val.t = t ∧ y.val.t = q.val.t ∧ y.val.m = q.val.m ∧
        q.val.l = n ∧ y.val.l = m := by
  obtain ⟨i,h,g⟩ :=
    ((Eon.high_iff.mp (Years.of_eventually (eventually_ge_atTop l))).and
      (Eon.high_iff.mp (Years.of_eventually (eventually_ge_atTop u)))).exists
  obtain ⟨_,h,g⟩ := (h.and g).exists
  refine ⟨i+1,succ ?_⟩
  filter_upwards [h]; rintro n ⟨q,h,e⟩
  apply succ
  filter_upwards [g]; rintro m ⟨y,g,f⟩
  exact ⟨q,y,h,g,by rw [e,f]; exact ⟨rfl,rfl,rfl,rfl,rfl⟩⟩


variable [Subsingleton R.I]
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [Crossing R.p R.k R.n R.E] [ReelBase R] [ReelLegend R]
    {r : S.Rattle} {A : Ordnance S} {B : Ordnance r.dst} {F : r.Flame A}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
    {dA : Dial S σ} {dB : Dial r.dst τ} {E : A.Edition ρ}
    {g : (σ → ℚ) →ₗ[ℚ] (ρ → ℚ)} {f : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)}
    {j a : ℕ}

variable [BMLaws (Space R.k)] [CycleAPI R.k] [ChargeAPI R.k] [EAPI R.k] [WK.StackAPI R.k]
    [MarkerAPI R.p R.k R.n R.E] [ClearSky R] [PastryAPI.{1} R]

/-- Additional output for Journey. Use common tuples, recipes with any
voucher witnesses. Choose a common sufficiently fine menu. Go through
the recut as in Journey; for any high joint rig, for each charged term,
the actual WK pulls on that rig have a Filling for their difference. -/
theorem exchange (fleet : Fleet S)
    (z : r.Hot) (peak : F.Meets dA dB E g f)
    (a₀ : A.WTReady) (b₀ : (mate A B).WTReady) (v : dA.Valid) (v' : dB.Valid)
    (ok : F.Ok) (ma : r.Match A (mate A B)) (ex : r.Exact A.N)
    {o : r.Spark A} (sv : o.Valid) (tide : Tide F (mate A B))
    {ι : Type} (D : Finset ι)
    (e : ι → (S.profile z.i).Aux → ℕ) (x : ι → Input r.dst z.i a)
    {l : Years r.dst a B.floor} {u : Years S a A.floor}
    {c : (daily (mate A B) dB z.i l).cells} {d : (daily A dA z.i u).cells}
    (L : (daily (mate A B) dB z.i l).Recipe j
      (∑ h ∈ D, l.2.1.legend z.i (e h) (x h)) c)
    (G : (daily A dA z.i u).Recipe j
      (∑ h ∈ D, u.2.1.legend z.i (e h) (bounded.act z.swingCorr (x h))) d)
    {k w} (wk : Witness L k) (ww : Witness G w) :
    ∃ t, ∀ (P : A.D.Batch), (∀ i, Row A.D a t (P.V i) (P.plaque i)) →
    ∀ (K : Finset ℤ) (δ : ℤ),
    ∀ᶠ n in atTop, ∀ᶠ m in atTop, ∀ roll : r.Roll A F.M (mate A B) m n,
      roll.Fair F → Runs (wall r A.T).current roll.arch →
      ∀ᶠ Y in atTop, ∀ i : P.I × K, ∃ s : Serving E z.i j Y, s.Filled ∧
        Left (B := B) s L k δ (P := P) i roll.arch (wall r A.T).dot
          (wall r A.T).current (r.swingChord A B f) ∧ Right s G w δ (P := P) i g := by
  cases fleet
  obtain ⟨t,go⟩ := setup l u
  refine ⟨t,?_⟩
  intro P hp K δ
  filter_upwards [go] with n gn
  filter_upwards [gn, eventually_ge_atTop F.min,S.eventually_bright,
    eventually_gt_atTop n] with m set mi bl gap
  obtain ⟨q,y,le,ge,rfl,et,em,rfl,rfl⟩ := set
  intro roll fair run
  have pastry : Tart z peak q y roll :=
    tart_rule z peak a₀ b₀ v v' ex ok (Wallways.narrow (B := mate A B) ma sv) roll fair run mi bl et em gap
  apply eventually_all.mpr
  intro i
  filter_upwards [pastry (servePiece L wk.1) (servePiece G ww.1) (x := x) (e := e) (b := D)
    (i.2.val + δ) le ge wk.2 ww.2 (hp i.1)]
  rintro Y ⟨s,p,L',G'⟩
  have pass := (Wallways.passage z A (mate A B) a₀ b₀ ma ex sv ok tide peak).1
  have bk := backlit_wall z a₀.body fair run
  refine ⟨s,p,?_,right a₀.body (m := ww.1) G'⟩
  change Left (B := mate A B) s L k δ (P := P) i roll.arch (wall r A.T).dot
    (wall r A.T).current (r.swingChord A B f)
  refine left pass bk (z := wk.1) ?_
  rw [← dot_wall z.i]
  exact L'

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
