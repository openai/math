module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Tug
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Row
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Also
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Harp
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.CrossingWall

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open Lab Lamp Canal _root_.Filter WT
section
variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]

private lemma faces_sum {ι : Type} {N : Node R.k} {d : EStamp N.gd} {j : ℕ}
    {x y : ι → N.E} (b : Finset ι)
    (h : ∀ i, Node.Faces d j (x i) (y i)) :
    Node.Faces d j (∑ i ∈ b, x i) (∑ i ∈ b, y i) := by
  choose k deg eq using h
  refine ⟨∑ i ∈ b, k i, ?_, ?_⟩
  · intro t
    rw [map_sum]
    exact (Op.graded _ _).sum_mem fun i _ => deg i t
  rw [map_sum,← Finset.sum_sub_distrib,map_sum]
  exact Finset.sum_congr rfl fun i _ => eq i
end

variable {r : S.Rattle} {A : Ordnance S} {B : Ordnance r.dst} {F : r.Flame A}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
    {dA : Dial S σ} {dB : Dial r.dst τ} {E : A.Edition ρ}
    {g : (σ → ℚ) →ₗ[ℚ] (ρ → ℚ)} {f : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)}
    {a : ℕ} {q : Years r.dst a B.floor} {y : Years S a A.floor}
    [Subsingleton R.I] [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [Crossing R.p R.k R.n R.E] [ReelBase R] [ReelLegend R]

/-- For each pair of pieces realizing the palette charges of corresponding markings,
and at a label read in both pieces: pieces themselves admit actual WK and price pulls
on sufficiently high joint rigs, with a Pastry filling for their difference there. -/
def Tart (z : r.Hot) (_peak : F.Meets dA dB E g f)
    (q : Years r.dst a B.floor) (y : Years S a A.floor)
    (roll : r.Roll A F.M (mate A B) y.val.l q.val.l) : Prop :=
  ∀ {j l u} (s : Piece (mate A B) dB z.i l j) (t : Piece A dA z.i u j)
    {ι : Type} {e} {x : ι → r.dst.Scroll z.i a} {b}
    {V c} (δ : ℤ),
    l ≤ q → u ≤ y →
    s.Reports e x b → t.Reports e (fun i => bounded.act z.swingCorr (x i)) b →
    Row A.D a y.val.t V c →
    ∀ᶠ Y in atTop, ∃ h : Serving E z.i j Y, h.Filled ∧
      Across roll.arch (fun c d => c.g z.i = d.g z.i) (wall r A.T).current
        (pickRow l z.i δ c) Y.r.scan f s.tray h.x.tray ∧
      Straight (pickRow u z.i δ c) Y.r.scan g t.tray h.y.tray


def TartRule (z : r.Hot) (B : Ordnance r.dst)
    (peak : F.Meets dA dB E g f) (a : ℕ) : Prop :=
  A.WTReady → (mate A B).WTReady → dA.Valid → dB.Valid →
  r.Exact A.N → F.Ok → Narrow (wall r A.T).current B.T →
  ∀ {q : Years r.dst a B.floor} {y : Years S a A.floor}
    (roll : r.Roll A F.M (mate A B) y.val.l q.val.l),
    roll.Fair F → Runs (wall r A.T).current roll.arch →
    F.min ≤ y.val.l → S.Bright y.val.l →
    y.val.t = q.val.t → y.val.m = q.val.m → q.val.l < y.val.l →
    Tart z peak q y roll

variable [BMLaws (Space R.k)] [CycleAPI R.k] [ChargeAPI R.k] [EAPI R.k] [WK.StackAPI R.k]
    [LandAPI S] [OverAPI R] [R.Valid] [MarkerAPI R.p R.k R.n R.E]
    [ChartedAPI R.k] [ReelWarm R] [GlowAPI R] [PastryAPI.{1} R]
    [ScanAPI R] [PlateauAPI R] [BlinkLaw R]
    [DarkAPI R] [VNearAPI R.k] [CrossWall R] [ReelLegible R]

theorem tart_rule (z : r.Hot) (peak : F.Meets dA dB E g f) :
    TartRule z B peak a := by
  intro a0 b0 va vb ex ok narrow q y roll fair run mi bl et em gap
    j l u s t ι e x b _ coin δ le ge ls ts row
  have : Subsingleton r.Hot := ⟨fun _ _ => Shape.Rattle.Hot.ext (Subsingleton.elim ..)⟩
  obtain ⟨D,stamp⟩ := ok.unary z z.solo
  obtain ⟨c,digs,faces⟩ := CrossWall.wall z a0.body b0.body ex ok stamp peak
    q.2.1 y.2.1 et.symm em.symm gap y.2.2 mi fair
  let w := dab y.val.t δ coin
  have ly : l.val.t ≤ y.val.t := le.1.trans_eq et.symm
  have wy : NiceDye y w := row.ok δ le_rfl
  have wq : NiceDye q w := by unfold NiceDye; rw [← et]; exact wy
  have rwq : w.Reads 1 0 some w (R.keystone q.val.t) :=
    Setting.Dye.reads_one rfl fun k =>
      (Plaques.subset_flood ..).antisymm ((wq.coin k).fixed.flood_sub .rfl)
  have pair : Paired (wall r A.T).current (fun c d => c.g z.i = d.g z.i) := by
    intro K _ _ _ _ i j e
    rcases (wall r A.T).paired e with ⟨b,c,g,u,v⟩ | d
    · exact .inl ⟨b,c,congrFun g z.i,u,v⟩
    · exact .inr d
  obtain ⟨L,-,n,ls⟩ := s.grow b0.body vb le ls (row.ok δ ly).clear wq.clear
    (read_dab _ _ ly) (eventually_true _)
  obtain ⟨R',-,m,rs⟩ := t.grow a0.body va ge ts (row.ok δ ge.1).clear wy.clear
    (read_dab _ _ ge.1) (eventually_true _)
  let W := overStreet E F.toHeat y.2.1 z.i roll.one_le Unit
  have wr : W.Ready := over_ready a0.body ok.valid.toValid peak.sends y.2.2 mi
  have := wr.soon a0.body
  obtain ⟨Z,⟨S',sl,V,v,Q,ferry⟩,T',tr,right⟩ := eventually_and.mpr
    ⟨tug digs wr.ok (fun X => peak.valid.healthy a0.body (wr.ok X))
        wq.clear wy.clear rwq run pair narrow L.slice,
      rise a0.body va peak.sends peak.valid peak.left mi (pick y z.i w) R'.slice⟩
    |>.exists
  have ee := faces_sum b (fun i => faces (e i) (x i) j)

  have face : Node.Faces (D.seam y.2.1 z.i roll.one_le Unit) j (EO.charge S'.k) (EO.charge T'.k) := by
    refine ee.like ?_ ?_
    · rw [sl, ← Node.Roof.pull_charge, ← Node.Roof.pull_part, n, Node.Roof.pull_part,map_sum]
    · rw [tr, ← Node.Roof.pull_charge, ← Node.Roof.pull_part, m,
        Node.Roof.pull_part,map_sum]
      simp_rw [Node.Map.pull_roof]
      try rfl
  let C := overTown E F.toHeat z.i a roll.one_le Unit
  have hv := ok.valid.toValid
  have : C.city.Wealthy :=
    (OverAPI.city a0.body peak.valid hv peak.sends z.i a roll.one_le y.2.2 mi bl Unit).1
  let b' : Years S a y.val.l := ⟨y.val,y.2.1,le_rfl⟩
  have served := serve a0.body peak.valid C a0.portrait
    (ReelWarm.rim D (heat_chart hv) z.i a bl roll.one_le Unit)
    (OverAPI.backed E F.toHeat D z.i a roll.one_le Unit)
    (fun d => d.2.1.reed_valid ..)
    (fun d => over_ok peak.sends (mi.trans d.2.2))
    (fun _ => over_cap)
    (b := b') (X := Z) S' T' face wy
  filter_upwards [served]; rintro Y ⟨h,p,h₁,h₂⟩
  exact ⟨h,p,⟨_,_,_,_,⟨_,_,_,_,ls,_,_,_,ferry⟩,h₁⟩, (rs.trans right).trans h₂⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
