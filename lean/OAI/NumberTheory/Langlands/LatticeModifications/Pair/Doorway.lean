module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.CorridorBond
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts

/-!
# Comparing intrinsic pairings

We package the ambient assumptions for the numeric theory, and use
comparisons that are checkable before batching (and therefore ultimately
before even choosing the wide grids).

Useful cases are:
* changing stamp in one slot;
* restricting to a subinventory, same stamps;
* changing palette width or fee.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]

structure Hall.Plays (x : Hall S) : Prop where
  good : x.Good
  complete : LengthComplete x.coeff
  batch : x.batch.Good
  covers : x.batch.Covers
  shift : LinearShift x.cat

universe u
variable {x y z : Hall.{u} S} {M : Type} [GeneralizedBooleanAlgebra M] {bank : Bank S}

namespace Deal

structure Plays (d : Deal x y M) (bank : Bank S) : Prop where
  left : x.Plays
  right : y.Plays
  closed : bank.Closed
  valid : d.Valid bank

def Lit (bank : Bank S) (x : Hall S) (χ : x.cat → ℂ) : Prop :=
  ∃ g : Booth x.batch, g.Good ∧ ∃ K, CQuotes bank g χ K

variable {d : Deal x y M}

lemma Plays.good (h : d.Plays bank) : d.Good bank :=
  ⟨h.valid,h.left.good,h.right.good,h.left.complete,h.right.complete,h.closed⟩

lemma Plays.swap (h : d.Plays bank) : d.swap.Plays bank :=
  ⟨h.right,h.left,h.closed,h.good.swap.toValid⟩

lemma Plays.cut {b : Bond x z} (h : d.Plays bank) (hb : b.Good) (hz : z.Plays) :
    (b.cut d).Plays bank :=
  ⟨hz,h.right,h.closed,Bond.valid hb h.good⟩

lemma Plays.batch (h : d.Plays bank) : d.batch.Good bank :=
  ⟨h.valid.batch h.closed h.left.good.scale.exact h.right.good.scale.exact h.left.shift
    h.right.shift, h.left.batch,h.right.batch,h.left.complete,h.right.complete,h.closed⟩

abbrev color (d : Deal x y M) (bank : Bank S) (Ω : M) := d.batch.ink bank Ω

end Deal

namespace Arch

abbrev localArch (h : House S) : Arch h h where
  send := AF.id _
  seed := AI.refl _
  coeff := AF.id _

lemma localArch_good (h : House S) : (localArch h).Good :=
  ⟨AF.scales_id _, fun _ _ => ⟨IsoA.refl _⟩⟩

omit [GeneralizedBooleanAlgebra M] in
lemma localArch_holds (d : Deal x y M) (i) : (localArch x.toHouse).Holds d d i := by
  let a := localArch x.toHouse
  let c : a.Square (x.atom i) (x.atom i) := AI.refl _
  have l (T) : (a.chart c T).hom = aid _ := by
    change (((x.atom i).run T).hom ≫ₐ aid _ ≫ₐ (x.atom i).view.map (aid _)) ≫ₐ _ = _
    rw [AF.map_aid, Mor.aid_seq, Mor.seq_aid]
    exact IsoA.hom_inv _
  refine ⟨i,c,fun j ω B _ => ?_⟩
  rw [Match, l, Mor.aid_pull]
  exact AF.id_sub _

end Arch

namespace Deal

variable [TensorMeasured S] [ValueAPI.{max u 1,max u 1}]
  [PlotAPI.{max u 1,max u 1,max u 1}]
  {d : Deal x y M} {χ : x.cat → ℂ} {ψ : y.cat → ℂ}
  {e : Deal z y M} {β : z.cat → ℂ} {a : Arch x.toHouse z.toHouse}

lemma Plays.accounts (h : d.Plays bank) : d.batch.Accounts bank :=
  Deal.accounts h.batch h.left.covers h.right.covers

lemma color_swap (hd : d.Plays bank) (qx : Lit bank x χ) (qy : Lit bank y ψ) (Ω) :
    d.swap.color bank Ω ψ χ = d.color bank Ω χ ψ := by
  obtain ⟨_,hg,_,qx⟩ := qx
  obtain ⟨_,hh,_,qy⟩ := qy
  rw [color, ← swap_batch]
  exact hd.accounts.ink_swap (by rw [swap_batch]; exact hd.swap.accounts) hg hh qx qy Ω

lemma out (hd : d.Plays bank) (he : e.Plays bank)
    (ha : a.Good) (holds : ∀ k, a.Holds d e k) (qz : Lit bank z β) :
    d.batch.Exit e.batch bank β a := by
  obtain ⟨_,hg,qg⟩ := qz
  exact ⟨he.batch, he.accounts, ha, _, hg, fun _ =>
    Arch.holds_batch hd.left.good.scale.exact he.left.good.scale.exact ha.scale.exact
      (fun _ => holds _), qg⟩

lemma under (hd : d.Plays bank) (he : e.Plays bank)
    (qx : Lit bank x χ) (qy : Lit bank y ψ) (qz : Lit bank z β)
    (ha : a.Good) (holds : ∀ k, a.Holds d e k)
    (eq : χ = β ∘ a.obj) (Ω) :
    d.color bank Ω χ ψ = e.color bank Ω β ψ := by
  obtain ⟨_,hg,_,qy⟩ := qy
  exact across hd.batch hd.left.covers
    (out hd hd (Arch.localArch_good _) (Arch.localArch_holds _) qx)
    (out hd he ha holds qz) eq hg qy Ω

lemma underRight {e' : Deal x z M} {a' : Arch y.toHouse z.toHouse}
    (hd : d.Plays bank) (he : e'.Plays bank)
    (qx : Lit bank x χ) (qy : Lit bank y ψ) (qz : Lit bank z β)
    (ha : a'.Good) (holds : ∀ k, a'.Holds d.swap e'.swap k)
    (eq : ψ = β ∘ a'.obj) (Ω) :
    d.color bank Ω χ ψ = e'.color bank Ω χ β := by
  rw [← color_swap hd qx qy, ← color_swap he qx qz]
  exact under hd.swap he.swap qy qx qz ha holds eq _

/-- Compare across simultaneous movements (e.g., changing inventories
while keeping both stamps literally), given a bond on each side and the
resulting identity for contact kernels. -/
lemma along {w : Hall.{u} S} {e : Deal z w M} {γ : w.cat → ℂ}
    (hd : d.Plays bank) (he : e.Plays bank)
    (qx : Lit bank x χ) (qy : Lit bank y ψ) (qz : Lit bank z β) (qw : Lit bank w γ)
    {p : Bond x z} {q : Bond y w} (hp : p.Good) (hq : q.Good)
    (ker : ∀ k l ω, e.ker k l ω =
      ((p.wire k).hom ⊗ₐ (q.wire l).hom).pull (d.ker (p.pick k) (q.pick l) ω))
    (left : χ = β ∘ p.arch.obj) (right : ψ = γ ∘ q.arch.obj) (Ω) :
    d.color bank Ω χ ψ = e.color bank Ω β γ := by
  let mid := p.cut d
  have hm : mid.Plays bank := hd.cut hp he.left
  refine (under hd hm qx qy qz hp.arch (Bond.holds hp d) left _).trans
    (underRight hm he qz qy qw hq.arch ?_ right Ω)
  intro l
  obtain ⟨j,c,h⟩ := Bond.holds hq mid.swap l
  refine ⟨j,c,fun k ω B eB => ?_⟩
  suffices e.swap.ker l k ω = (q.cut mid.swap).ker l k ω by rw [this]; exact h k ω B eB
  simp only [Bond.cut]
  rw [show mid = p.cut d from rfl, p.flip]
  simp only [swap, ker, ← Mor.seq_pull]
  rw [← Mor.seq_assoc, wr_seq_wl, tBraid_nat]

end Deal

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
