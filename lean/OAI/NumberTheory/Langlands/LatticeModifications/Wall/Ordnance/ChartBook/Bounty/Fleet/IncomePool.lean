module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.IncomeFunds
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Fleet.Group

/-! # Grouping pools the incomes -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open _root_.CategoryTheory DG Lab AG WTProgram
variable {R : Roster} {S : Shape R} [BM (Space R.k)] [WTProgram R]
  {A : Ordnance S} {σ : Type} [Finite σ]
  {d : Dial S σ}
  {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}

namespace Fleet

open Venue (Purse mix pool)
open Catalog (family)
open Filter Topology

variable (st : State A d i j e)
    {I : Type} {U : UFrame I} {V : I → Venue (orthant σ)}
    {p : ∀ k, (A.alcove d).Bounty (V k)} {T : Tariff}
    (h : Fleet U p T)
include st h

theorem income_purse (z) :
    Purse U V (orthant σ).base (fun k => (p k).income i j e z) where
  eventually := (h.pays.and h.crew.staffed).mono fun _ a =>
    a.1.income_isCharge st z a.2
  bound :=
    let ⟨_,_,b⟩ := income_uniform st z T (orthant σ).unit_pos
    ⟨_,(h.pays.and h.crew.staffed).mono fun _ a => b a.1 a.2⟩

variable [Price.InitialAPI] [BookLaw]

theorem tendsto_income (z)
    {X : (mix U V).C.Obj} {l : (family U V).bup.pre.Obj}
    (a : (family U V).bup.ob l ≅ X) :
    Tendsto (fun k => (p k).income i j e z (l.1 k)) U.f
      (𝓝 ((group U p).income i j e z X)) := by
  obtain ⟨m,b⟩ := l.2.mass
  have y := (orthant σ).unit_pos
  refine st.tendsto z T _ y m U.f (h.group_pays.trusted X h.crew.mix)
    (ν := fun k => (p k).stamp (l.1 k)) ?_
    (fun _ _ t => h.wage_tendsto t.1 t.2 a)
  filter_upwards [b,h.pays,h.crew.staffed] with k b h v
  have g := h.affords (l.1 k) v y.nn
  change ((1 : ℝ) • ((V k).P.fare _ (l.1 k))).m ≤ m at b
  rw [one_smul] at b
  exact ⟨h.trusted _ v, g.nn, g.nonneg.trans b,
    fun x _ _ _ c => (g.bound x c).trans
      (mul_le_mul_of_nonneg_left b (T.bill_nonneg _ c.pos.le))⟩

theorem income_pool (z) :
    (group U p).income i j e z =
      pool U V (fun k => (p k).income i j e z) := by
  funext X
  have v := h.crew.stock.inPrint
  obtain ⟨_,⟨a⟩⟩ := v.valid.exists_rep X
  exact tendsto_nhds_unique (h.tendsto_income st z a)
    (((h.income_purse st z).cash.summable v).tendsto_at v.valid a)

end Fleet
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
