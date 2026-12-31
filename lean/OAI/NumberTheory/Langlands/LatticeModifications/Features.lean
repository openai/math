module

public import OAI.NumberTheory.Langlands.LatticeModifications.SalvageLease
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Rendering
public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleRecord

/-!
# Ripe prices on the finale

Applies also to pursed prices (on sufficiently high rigs with scaffolding).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall Wall.Ordnance Wall.Ordnance.ChartBook
open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Film Euler _root_.Filter

section

variable {R : Roster} {S : Wall.Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ} {X : A.Rig}

theorem Matinee.Valid.on_paper {G : Matinee b} (v : G.Valid) {x : b.shelf.Active X}
    {p : Paper (b.q X)}
    (k : ∀ ⦃s⦄, (b.q X).dir.Eligible s → G.showAt X s = watch (b.q X).dir.old (p.read s))
    {u} (a : u ∈ ripe x) :
    v.redeem u = watch (b.q X).dir.old (checkOut x p u) := by
  rw [a v]
  change _ = watch _ (p.sketch (record x u))
  have h := record_mem x u
  generalize record x u = r at h ⊢
  induction h using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨_,s,rfl⟩ := e
    rw [chip_kiosk,k s,p.sketch_chip s]
  | zero => simp [p.sketch_zero]
  | add _ _ g h i j => rw [map_add,i,j,p.sketch_add g h,map_add]
  | smul _ _ g i => rw [map_smul,i,p.sketch_smul _ g,map_smul]

namespace Wall.Ordnance.ChartBook.Bounty

variable {V : Lab.Venue (orthant σ)} {w : b.Bounty V} {t : Tariff} {d : ℕ}
    (h : w.Stable t) (v : ∀ Y, (w.play d Y).Valid)

include h

theorem Stable.ripe_charge {x : b.shelf.Active X} {u} (a : u ∈ ripe x) :
    IsCharge (C := V.C.triCat) (fun Y => (v Y).redeem u) := by
  intro Y Z T e
  dsimp only
  rw [a (v Y),a (v Z),a (v T)]
  have k := record_mem x u
  generalize record x u = r at k ⊢
  induction k using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨_,s,rfl⟩ := m
    simp only [Matinee.Valid.chip_kiosk]
    refine rune_ext fun l => ?_
    rw [map_add,(v Y).reflects x s,(v Z).reflects x s,(v T).reflects x s]
    exact h.isCharge x (s.scaleGloss x.healthy.valid l) e
  | zero => simp
  | add _ _ _ _ i j =>
    simp only [map_add,i,j]
    exact add_add_add_comm ..
  | smul _ _ _ i => simp only [map_smul,i,smul_add]

theorem Stable.purse_charge (g : b.Scaffold) {u} (a : u ∈ b.purse) :
    IsCharge (C := V.C.triCat) (fun Y => (v Y).redeem u) := by
  have := g.ample
  obtain ⟨_,x,k⟩ := (g.active.and (ripening g a)).exists
  exact h.ripe_charge v (k x)

end Wall.Ordnance.ChartBook.Bounty

end

namespace Author.Album.Spool

open Supply _root_.Filter Lander Emission _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory DG
open Wall Wall.Ordnance
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {border : Legend.Patch l}
  {I Kyr : Type} {U : UFrame I} {V : UFrame Kyr}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {b : Album x U} {a a' : b.Snap} {p₀ : a.Photo} {p₁ : a'.Photo}

variable [Serre.Available.{0}]
    {r : Spool x U V} {c : Seal.Mode}


/-- Recovery of ripe prices via vertical salary.
Use in particular with a paper supplied by `h.printed`. -/
theorem Archived.redeem (h : r.Archived p₀ c) {z} {j : p₀.stage.book.shelf.Active z}
    {P'} (g : r.Replays p₀ z P') {l'}
    (rev : (r.board p₀ z P' c).Revival (r.scan p₀.g a c) l') (X)
    {w : Paper (p₀.counter z)}
    (k : w.read = (Till.salary V (r.board p₀ z P' c).T · (l'.obj X)))
    {u} (price : u ∈ ripe j) :
    (h.valid X).redeem u = watch (p₀.counter z).dir.old (checkOut j w u) := by
  obtain ⟨_,n,_,m⟩ := h.printed j g rev X
  exact (h.valid X).on_paper (fun _ i => by rw [n.reads i,k,m]) price

theorem Playbill.ripe_charge (h : r.Playbill p₀ c)
    {z} {j : p₀.stage.book.shelf.Active z} {u} (k : u ∈ ripe j) :
    IsCharge (C := (r.finale p₀.g a c).C.triCat) (fun X => (h.valid X).redeem u) :=
  h.pays.toStable.ripe_charge h.valid k

end Author.Album.Spool

end OAI.NumberTheory.Langlands.LatticeModifications

/- Variant of `Channel.air_charge`, usable directly with `Playbill.pays` and `Playbill.valid`. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Channel

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Film AG Space _root_.Filter Euler Ordnance _root_.Topology
open scoped CoeffNorm

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
  {σ τ : Type} [Finite σ] [Finite τ]
  {d : Dial S σ} {b : B.ChartBook τ} {f : Chord A σ B τ}
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [ReelBase R] [ReelLegend R]
  {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
  [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
  [ChowPointAPI R.k] [ProperCancel (Space R.k)]
  {p : Freight (A.alcove d) b f}

theorem play_charge (h : Channel p i j e)
    (C : Canvas A.D)
    {V : Lab.Venue (orthant τ)} {w : b.Bounty V} {n : ℕ}
    {t} (g : w.Stable t) (v : ∀ Y, (w.play n Y).Valid) (z) :
    IsCharge (C := V.C.triCat) (fun Y => broadcast p i j e C (v Y) z) := by
  intro X Y Z e'
  have := replay_neBot C z
  obtain ⟨u,x,y,z⟩ := ((h.air C (v X) z).and ((h.air C (v Y) z).and (h.air C (v Z) z))).exists
  dsimp only
  rw [← x, ← y, ← z]
  exact g.purse_charge v h.sb (h.sent u) e'

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Channel
