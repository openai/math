module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Recipe.Ear
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster.Airing

/-! # Paying chamber measurements -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster

open AG Space Mint Stars Ordnance Filter _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {A : Ordnance S} [ReelBase R]
  {i : R.I} {X Y : A.Rig} {s : Seat (rig X)}

variable {σ : Type} [Finite σ] {d : Dial S σ} {j : ℕ}

open WT

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]

/-- One payment by Payroll, in the one-slot chamber.
Thus e.g. any Recipe together with any Menu and coefficients
(the fields test/large of an airing correspond to those of the menu).
-/
structure Payer (A : Ordnance S) (d : Dial S σ) (i : R.I) (j : ℕ) extends Airing A where
  α : (q.node i Unit).E
  cell : (daily A d i q).cells
  recipe : (daily A d i q).Recipe j α cell

namespace Payer

variable (m : Payer A d i j)

abbrev Loads (z : (A.alcove d).shelf.Active X) :=
  m.recipe.offer.House m.P m.K m.k (A.alcove d) z

lemma menu : m.recipe.offer.Menu m.P m.K m.k :=
  ⟨m.test,m.large⟩

/-- Encoding this value in WK. -/
lemma witness {g : Ledger A i} (pay : m.Decodes j m.α g) :
    ∃ w, m.recipe.frame.Matches m.recipe.script j w ∧ m.sum w = g := by
  obtain ⟨v,a,e⟩ := m.recipe.voucher.witness
  obtain ⟨t,h⟩ := (pay (m.casts e)).exists
  refine ⟨_,?_,h⟩
  intro _ _ ok Y u r sub
  rw [Node.Map.kPull_sift,Node.Map.kPull_sift]
  exact (a ok u r sub).sifted R.p t

end Payer

namespace Payroll

universe u v

variable {ι : Type u} (m : ι → Payer A d i j)

abbrev Lines := (k : ι) × (m k).Row

abbrev loads (z : (A.alcove d).shelf.Active X) := ∀ k, (m k).Loads z

abbrev item {z : (A.alcove d).shelf.Active X} (l : loads m z) (u : Lines m) :
    (deskAt d X).desk.Script :=
  (l u.1 u.2).load

abbrev factor (u : Lines m) := (m u.1).factor u.2

variable [Fintype ι]

def Computes {z : (A.alcove d).shelf.Active X} (l : loads m z) :=
  (deskAt d X).desk.SumFormula (item m l) (factor m)


/-- Payroll formula on sufficiently late rigs.
See `plate` for the interpretation with actual Euler readings. -/
def Pays (b : A.Body) (hd : d.Valid) (X : A.Rig) (r : List (deskAt d X).E)
    (p : (deskAt d X).desk.Poly) :=
  ∀ᶠ Z : A.Rig in atTop, ∀ (z : (A.alcove d).shelf.Active Z)
    (l : loads m z) (f : X.Arrow Z),
    Computes m l (r.map (relay b hd f).depth) ((relay b hd f).poly p)

variable {m}

theorem pays [CarryAPI R.toGround] [MarkerAPI R.p R.k R.n R.E] [ScanAPI R]
    (b : A.Body) (hd : d.Valid)
    (power : OnAir.{u,v} A b) {g : ι → Ledger A i}
    (pay : ∀ k, (m k).Decodes j (m k).α (g k))
    {r p} (hr : r ≠ [])
    (f : BroadcastFormula.{v} d X j r p (∑ k, g k)) :
    Pays m b hd X r p := by
  by_cases h : ∃ (Y : A.Rig) (y : (A.alcove d).shelf.Active Y), Nonempty (loads m y)
  case neg =>
    exact Eventually.of_forall fun _ _ L => (h ⟨_,_,⟨L⟩⟩).elim
  obtain ⟨Y,y,⟨l⟩⟩ := h
  choose w ok eq using fun k => (m k).witness (pay k)
  let name (u : Lines m) := (m u.1).q.hear i ((m u.1).dye u.2) (w u.1)
  have rep (u : Lines m) :
      Represents d Y j (l u.1 u.2).load (name u) :=
    (m u.1).recipe.represents b hd (l u.1) (ok u.1) u.2
  have e : ∑ u, factor m u • name u = ∑ k, g k := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun k _ => eq k
  rw [← e] at f

  filter_upwards [power hd rep hr f,eventually_ge_atTop Y]
  rintro Z done ⟨a⟩ z L v
  have e' :
      (fun u => (relay b hd a).script (l u.1 u.2).load) = item m L :=
    funext fun u =>
      (m u.1).recipe.relay_load b hd (l u.1) a (L u.1) u.2
  rw [Computes, ← e']
  exact done v (fun _ => a)


theorem plate {z : (A.alcove d).shelf.Active X}
    {l : loads m z} {r p} (h : Computes m l r p) (hr : r ≠ [])
    {D : TriCat} {S χ} (laws : (deskAt d X).desk.Laws D S χ)
    {read : (deskAt d X).desk.Script → D → (deskAt d X).desk.Poly}
    (ok : ∀ q, (deskAt d X).dir.Eligible q →
      (deskAt d X).desk.Reads D S χ q (read q))
    {Z} (x : Collapse.Joint S r Z) :
    ∑ k, Offer.plate (l k) (m k).c (fun q => read q Z) = Euler.diff p (χ Z) := by
  have e u : (deskAt d X).dir.Eligible (item m l u) :=
    (l u.1 u.2).eligible
  have eq := laws.sum_read (fun u => ok _ (e u)) (fun u => (e u).sound) h hr Z x
  rw [Fintype.sum_sigma] at eq
  exact eq

end Payroll
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster
