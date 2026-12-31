module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Raise
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Glint
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Sends
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Legible

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open Lamp Canal _root_.Filter

variable {A : Ordnance S} {σ : Type} [Finite σ] {E : A.Edition σ} {j : ℕ}

open Lab

variable [ReelBase R] [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [ReelLegend R]
  {d : Dial S σ} {i : R.I} {a : ℕ}

structure Piece (A : Ordnance S) (d : Dial S σ) (i : R.I)
    (q : Years S a A.floor) (j : ℕ) where
  cell : A.Cell (q.2.1.layer i Unit)
  slice : Slice ((homeStreet A d q.2.1 i Unit).win cell) j

variable {q r : Years S a A.floor} (p : Piece A d i q j)

abbrev Piece.tray := p.slice.tray

variable {ι : Type}

def Piece.Reports (e : ι → (S.profile i).Aux → ℕ) (x : ι → S.Scroll i a) (b : Finset ι) :=
  EO.part j (EO.charge p.slice.k) = EO.part j (∑ i' ∈ b, q.2.1.legend i (e i') (x i'))

variable [Subsingleton R.I] [ScanAPI R] [GlowAPI R]
  [BMLaws (Space R.k)] [CycleAPI R.k] [ChargeAPI R.k] [EAPI R.k] [WK.StackAPI R.k]
  [ReelLegible R]

lemma Piece.grow (body : A.Body) (v : d.Valid) (le : q ≤ r)
    {e} {x : ι → S.Scroll i a} {b} (m : p.Reports e x b)
    {y z : A.D.Dye Unit} (hy : q.2.1.Clear y) (hz : r.2.1.Clear z)
    (g : z.Reads 1 0 some y (R.keystone q.val.t))
    {w : (homeStreet A d r.2.1 i Unit).cells → Prop}
    (tag : ∀ᶠ X in (homeStreet A d r.2.1 i Unit).soon, w X) :
    ∃ t : Piece A d i r j, w t.cell ∧ t.Reports e x b ∧
      Straight (pick q i y) (pick r i z) .id p.tray t.tray := by
  let st := homeStreet A d r.2.1 i Unit
  let m' := q.2.1.down r.2.1 le i Unit
  have vr := r.2.1.reed_valid i Unit
  obtain ⟨X,-⟩ := body.advance p.cell m' vr
  have ready : st.Ready := ⟨vr,⟨X⟩,fun _ => True.intro, fun _ _ _ => ⟨_,rfl⟩⟩
  have := ready.soon body
  obtain ⟨Y,t,f,h⟩ := (tag.and (st.builds body vr m' p.cell)).exists
  have valid := chamber_valid body v
  have n : (refineTo (A.chamber d) f).Nice :=
    ⟨body.ok _,fun _ => (valid.pull f True.intro _).symm⟩
  let u := q.2.1.step r.2.1 le i Unit
  obtain ⟨k,s⟩ := send (w := (homeStreet A d q.2.1 i Unit).win p.cell)
    (u := u) (w' := (homeStreet A d r.2.1 i Unit).win Y) n
    ((Edition.Into.refl _).token_good body valid True.intro True.intro f)
    (valid.healthy body True.intro)
    (read_dew (down_reads _ _ le _ hy hz g) h) h.glint.transform p.slice.pay
  refine ⟨⟨Y,_,_,s⟩, t, ?_, k⟩
  change EO.part _ (EO.charge (u.kPull _)) = _
  rw [← u.pull_charge, ← u.pull_part, m, u.pull_part, map_sum]
  refine congrArg (EO.part _) (Finset.sum_congr rfl ?_)
  intro i _
  rw [q.2.1.legend_step]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
