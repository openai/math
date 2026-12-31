module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Spoils
public import OAI.NumberTheory.Langlands.BrocadePebble

/-! # Assembly of both intake formulae -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open AG Space _root_.CategoryTheory GD Latch

variable {R : Roster} {S : Shape R} {c : S.Center}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [Good (pt R.k)] [ChernAPI R.k]
  [ChainOrientation R.p R.k R.n R.E]
  {A : Ordnance S} {n : ℕ+} {L : c.Latch A.T n}
  {J : c.Codex}
  (D : S.Batan) {ν : A.D.Trace} (bal : A.D.Balanced ν)

variable
  [ChartDimAPI R.k] [Cup.API R.k] [ECyAPI R.k]
  [CycleAPI R.k] [FlatAPI R.k] [EulerAPI R.k] [CarrierAPI R.k]
  [Brooke.Bay R] [LandAPI S]
  [SlipstreamAPI R] [RiseAPI R]
  [S.WeightLaw] [S.ChangeLaw] [S.RateAPI]
  [TileAPI R.k]

section Prize

variable
  [JetOrientation R.p R.k R.n R.E] [ChowPointAPI R.k]
  [ArenaLaws R] [TrimOrientLaws R] [AngleLaw R]
  [S.ExhibitLaw] [S.Nominal]
include bal

lemma prize_cell (j : L.Slate J)
    (b : A.Body) (t : A.Forge)
    (X : A.Rig) {U e} (p : L.Priced U X e)
    (ls : List ((S.Panel → ℝ) × ℝ)) :
    let C := (A.belt ν).crop X
    ∑ i, (C.row i).eval e *
        C.mass (ls.map (fun v => X.farm.hrz v.1 - v.2 • X.farm.cl e)) i =
      (n : ℕ) * ν.amount U * (J.form D).table ls / S.dim.factorial := by
  intro C
  have mint := t.minted bal X
  by_cases hl : ls.length = S.dim
  case neg =>
    rw [(J.form D).vanish hl,mul_zero,zero_div]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mint.vanishes (by rw [List.length_map,mint.dim]; exact hl),mul_zero]
  obtain ⟨h,q,v,f,sel,rfl⟩ := p
  let B := Fuselage.solo S L.high
  let W : X.farm.Skiff _ := X.M.skiff
  let g := B.soloLoad W (.refl _) q
  have r := take_home g f sel h.clopen rfl rfl (.refl X.r)
    (t.skiff X) (b.day X.cell) bal mint j.push j.stripe
    (L.ore B) (fun v => X.farm.hrz v.1) Prod.snd ls hl g.carry_ore (fun _ => j.ore_port ..) id
  rw [j.bare_table D B (t.skiff X).payload hl,Farm.Map.transplant_refl] at r
  simp only [id_eq,sub_zero] at r
  rw [mul_div_assoc]
  exact r

end Prize

variable [S.SectorPeakAPI]

open Ribbon

include bal in
lemma burst_cell (j : L.Slate J)
    (pos : ∀ i, 0 < S.panelDim i)
    {X : A.Rig} {U e} (p : L.Priced U X e)
    {f : Fan S} {F : A.Fort f} (h : F.Vetted)
    {i} (d : X.Dock (F.X i))
    (v : (S.Panel → ℝ) × ℝ) {z : ℝ} (hz : 0 ≤ z) (test : ℝ → ℝ) :
    let Y := F.X i
    let a := d.phi.transplant.fee e
    let C := (F.vault ν).crop i
    ∑ l, (test ((C.row l).eval a) - test 0) *
        C.load (Y.farm.hrz v.1 + z • Y.P.xi - v.2 • Y.farm.cl a) l =
      (test (n : ℕ) - test 0) * ν.amount U *
        charge S.panelDim f.speed (fun i => (xi S i,0)) (J.form D) v z := by
  obtain ⟨coin,q,w,s,sel,rfl⟩ := p
  intro Y a C
  obtain ⟨K,k,t⟩ := SectorPeakAPI.sector f
  obtain ⟨g,r⟩ := lift_wing K k d q (h.solid.dorsal i)
  let B := L.wing K
  let x := Y.farm.hrz v.1 + z • Y.P.xi
  have cg : g.carry (L.airPrice K v z) =
      x - v.2 • Y.farm.cl (d.phi.transplant.fee (L.cloak.face q)) := by
    rw [airPrice,map_add,map_smul,r,g.carry_ore,sub_add_eq_add_sub]
  have mint := h.minted bal i
  have eq := take_home g s sel coin.clopen d.over d.unit d.reads
    (h.skiff i) (h.solid.policy.day i) bal mint j.push j.stripe
    (fun _ => L.airPrice K v z) (fun _ => x) (fun _ => v.2)
    (List.replicate B.loadDim ()) (by simp) (fun _ => cg) (fun _ => j.air_port K k _) test
  simp_rw [List.map_replicate] at eq
  rw [← j.air_pay K D pos k t v hz]
  simp_rw [Farm.Crop.load,show C.dim = B.loadDim from mint.dim]
  exact eq

variable [CrownAPI S]
  [JetOrientation R.p R.k R.n R.E] [ChowPointAPI R.k]
  [ArenaLaws R] [TrimOrientLaws R] [AngleLaw R]
  [S.ExhibitLaw] [S.Nominal]

theorem spoils : Spoils S where
  win _ := by
    obtain ⟨h,high⟩ := (CrownAPI.eventually_gilded (S := S)).exists
    use h
    intro c k J D blue eq good
    have plunder (T : Trait S) n (p : T.Clips n) :
        ∃ s : k.Listed T n, Nonempty ((k.latch T n s).Slate J) := by
      obtain ⟨s,r,⟨g⟩⟩ := good T n p
      exact ⟨s, exists_slate g (high (k.latch T n s).pol.layer r)⟩
    have form : k.market.form = J.form D := eq
    refine ⟨blue,?_,?_⟩
    · intro A n p b t ν bal X U e r u ls
      obtain ⟨s,⟨j⟩⟩ := plunder A.T n p
      rw [form, ← ν.amount_eq u]
      exact prize_cell D bal j b t X ((k.prices n s ..).mp r) ls
    · intro A n pos p ν bal f F h i X U e r d x z y hy test
      obtain ⟨s,⟨j⟩⟩ := plunder A.T n p
      dsimp only [Brocade.discharge]
      rw [form]
      exact burst_cell D bal j pos ((k.prices n s ..).mp r) h d (x,z) hy test

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
