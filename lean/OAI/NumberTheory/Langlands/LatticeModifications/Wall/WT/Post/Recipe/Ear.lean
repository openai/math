module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Comb
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster.OnAir
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Activated

/-! # Scripts representing Ledger values -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Recipe

open AG Space Mint Stars Ordnance Filter _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {A : Ordnance S} [ReelBase R]
  {i : R.I} {X Y : A.Rig} {s : Seat (rig X)}

variable {σ : Type} [Finite σ] {d : Dial S σ} {j : ℕ}

open Aster Setting

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  {a : ℕ} {y : Year A a} {α : (y.node i Unit).E}
  {x : (daily A d i y).cells}

abbrev dye (r : (daily A d i y).Recipe j α x)
    (P : A.D.Batch) {K : Finset ℤ} (t : ℤ) (k : P.I × K) :=
  Dye.one (k.2.val + t) (Plaques.flood r.offer.U (P.plaque k.1))

variable [ScanAPI R]
    (b : A.Body) (hd : d.Valid) (r : (daily A d i y).Recipe j α x)
    {P : A.D.Batch} {K : Finset ℤ} {t : ℤ}
    {m : (A.alcove d).shelf.Active X}
    (l : r.offer.House P K t (A.alcove d) m)

include b hd

theorem newser_load [CarryAPI R.toGround] {w : (y.node i Unit).K}
    (h : r.frame.Matches r.script j w) (k) {v : y.Sel i X Unit}
    (read : v.Reads X.r.scan (y.yes.light i (r.dye P t k))) (le : cap (small X v) ⊆ s.cap) :
    (A.chamber d).Newser (z := pixel s) j ((bill s _ le).kPull w) (l k).load := by
  let c := pact (A.chamber d) v
  have base : c.Matches (l k).load j w := by
    obtain ⟨u,q,_,_,e⟩ := r.activated b hd l k
    unfold c
    rw [show v = select u from sel_unique read q,pact_select _ d]
    exact e.witness h
  intro _ _ ok Y a red ran
  let g : Y.Map c.view := ⟨_,a.map, fun _ hy => a.sub (le hy)⟩
  erw [← Node.Map.kPull_trans]
  change Y.Match _ j ((g.trans c.gaze).kPull w) _
  rw [Node.Map.kPull_trans]
  exact base ok g red ran

/-- Loaded term matches even the pull of any pure palette representative,
upon achieving Neat on the actual selector. -/
theorem newser_pure [CarryAPI R.toGround]
    (k) {v : y.Sel i X Unit}
    (read : v.Reads X.r.scan (y.yes.light i (r.dye P t k))) (le : cap (small X v) ⊆ s.cap)
    (neat : Node.Neat R.p j (bill s _ le) α) {w : (y.node i Unit).K}
    (pur : EO.charge w = EO.part j α) :
    (A.chamber d).Newser (z := pixel s) j ((bill s _ le).kPull w) (l k).load := by
  obtain ⟨z,m,e⟩ := r.voucher.witness
  obtain ⟨_,_,comb,eq⟩ := neat
  rw [eq w pur]
  intro _ _ ok Y a red ran
  exact (comb z e).conveys a (r.newser_load b hd l m k read le ok a red ran)

theorem represents [CarryAPI R.toGround] [MarkerAPI R.p R.k R.n R.E]
    {w : (y.node i Unit).K} (h : r.frame.Matches r.script j w) (k) :
    Represents d X j (l k).load (y.hear i (r.dye P t k) w) := by
  obtain ⟨u,q,_⟩ := r.activated b hd l k
  exact ⟨box (small X (select u)),_,X.cap_heath i _,Air.hear q (Set.Subset.refl _) w,
    r.newser_load b hd l h k q (Set.Subset.refl _)⟩

omit b hd [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [ReelBase R] [ScanAPI R] in
private lemma script_comp {P Q Z : Counter S σ} {f : P.Map Q} {g : Q.Map Z} {k : P.Map Z}
    (v : f.Good) (w : g.Good) (u : k.Good)
    (y : Q.Healthy) (z : Z.Healthy) (eq : g.comp f = k) (p) :
    (w.deskHom z).script ((v.deskHom y).script p) = (u.deskHom z).script p := by
  subst k
  rw [← Desk.Hom.script_comp, ← w.deskHom_comp]

theorem relay_load {n : (A.alcove d).shelf.Active Y}
    (v : X.Arrow Y) (l' : r.offer.House P K t (A.alcove d) n) (k) :
    (relay b hd v).script (l k).load = (l' k).load := by
  apply script_comp (l k).leg.good
    ((Edition.Into.refl _).token_good b (chamber_valid b hd) True.intro True.intro v.cell)
    (l' k).leg.good m.healthy n.healthy
  obtain ⟨u,p,e⟩ := (l k).booked True.intro
  obtain ⟨w,q,g⟩ := (l' k).booked True.intro
  rw [b.activate_uniq (y.yes.reed_valid ..) q (Turns.next p v),
    Cell.Arrow.transplant_trans] at g
  apply Counter.Map.ext
  · exact (l k).leg.base.trans (l' k).leg.base.symm
  · change v.transplant.fee.comp (l k).leg.map.fee = _
    rw [← e]
    exact g

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Recipe
