module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Spindle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Serve
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Row
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Tug
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.CrossingTurn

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

variable [ChartedAPI R.k] [ScanAPI R] [GlowAPI R] [ReelLegible R] [VNearAPI R.k]
    [DarkAPI R] [R.Valid] [Wheelways R]
    {m : r.Match A (mate A B)}
    {h : (r.wheel i).Ahead u v} {le : v.length + a ≤ b}
    {l q : Years r.dst a B.floor} {o p y : Years S b A.floor}

lemma freeze
    (a0 : A.WTReady) (b0 : (mate A B).WTReady) (va : dA.Valid) (vb : dB.Valid)
    (z : Spindle m dA dB f h le q y)
    (ln : l ≤ q) (rn : o ≤ p) (ry : p ≤ y) (t : q.val.t = p.val.t)
    (L : Piece (mate A B) dB i l j) (G : Piece A dA i o j)
    {D} {e} {x : ι → r.dst.Scroll i a}
    (left : L.Reports e x D)
    (right : G.Reports e (fun k =>
      (x k).post (bounded.turned _ _ _ u v h.src h.dst le) rfl) D)
    {V c}
    (ra : Row A.D a q.val.t V c) (rb : Row A.D b p.val.t V c)
    {δ δ' : ℤ} (shift : δ' = δ + (-(v.map Step.charge).sum)) :
    ∀ᶠ Y in atTop, ∃ s : Serving (A.chamber dA) i j Y, s.Ratio ((R.p : ℚ)^wordDim v) ∧
      Across (m.aspect (A.trivial (.plain S y.val.l)) z.rise) (wheel r).dot (wheel r).current
        (pickRow l i δ c) Y.r.scan f L.tray s.x.tray ∧
      Straight (pickRow o i δ' c) Y.r.scan .id G.tray s.y.tray := by
  have ha := ra.ok δ le_rfl
  have hb := rb.ok δ' le_rfl
  obtain ⟨s,_,ls,sl⟩ := L.grow b0.body vb ln left (ra.ok δ ln.1).clear ha.clear
    (read_dab _ _ ln.1) (eventually_true _)
  obtain ⟨g,_,rg,gr⟩ := G.grow a0.body va rn right (rb.ok δ' rn.1).clear hb.clear
    (read_dab _ _ rn.1) (eventually_true _)
  have co := R.isCO_keystone p.val.t
  obtain ⟨w,hw,reads⟩ := hb.child co (antitone R ry.1)
    (a0.portrait _ (R.isCO_keystone _) _ co.isCompact
      (fun _ p _ => R.pitch_compact_coord co.isCompact p _))
  have rw : w.Reads 1 (-(v.map Step.charge).sum) some (dab q.val.t δ c) (R.keystone q.val.t) := by
    rw [t]
    exact ⟨reads.mass.trans ((add_zero δ').trans shift),reads.cut⟩
  have valid := chamber_valid a0.body va
  obtain ⟨G',⟨s',k,W,d,Q,ferry⟩,re,el⟩ := g.grow a0.body va ry rg hb.clear hw.clear reads
    (tug z.digs (fun _ => True.intro) (fun _ => valid.healthy a0.body True.intro)
      ha.clear hw.clear rw (Wheelways.runs m _ _) (wheel r).paired (Wheelways.narrow m.mild _) s.slice)
  have sub : ((homeStreet A dA y.2.1 i Unit).win G'.cell).view.cap ⊆
      ptMap G'.cell.M.special.map ⁻¹' (y.2.1.layer i Unit).reed.heath i := by
    intro x u
    apply (Reed.Map.down (y.2.1.reed i Unit)).heath
    apply y.2.1.band_heath
    change ptMap (y.2.1.reed i Unit).openDry (ptMap G'.cell.M.special.map x) ∈ _
    erw [← ptMap_comp]
    exact u
  filter_upwards [serving a0.body valid True.intro (y.2.1.reed_valid ..)
    (y.2.1.light i w) sub s' G'.slice]
  rintro Y ⟨s'',_,ratio,n,n'⟩
  refine ⟨s'',ratio _ ?_,⟨_,_,_,_,⟨_,_,_,_,sl,_,_,_,ferry⟩,n⟩,(gr.trans el).trans n'⟩
  rw [k, ← Node.Roof.pull_charge, ← Node.Roof.pull_part, ls, Node.Roof.pull_part,map_sum,re,
    ← map_smul, Finset.smul_sum]
  exact congrArg (EO.part j) (Finset.sum_congr rfl fun i _ => z.pay _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
