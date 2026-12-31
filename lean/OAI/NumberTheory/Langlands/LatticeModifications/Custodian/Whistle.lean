module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Coupon

/-!
# Issuing buttons and readers

* `stoke`: choose a tenant on an eligible year. Guaranteed to have rank one
  even when the setup fails.
* `WhistleKit`: earning criterion for a reader using *only* a small ν-loss.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Mirror Supply
open scoped Ac Topology
open Pillar (Orchard Button)

section
variable {B : Bench} {p : Lamp B} (h : Holder p) {Y : B.N}

lemma Sleeve.floats (hh : Sleeve h) (l : p.Lit) {E : B.N}
    (he : B.rank E = 1) : l.palet.Floats E := by
  obtain ⟨D,hd,a⟩ := (hh.stock.ready.floats ((hh.valid.rank E).trans he)).absorb
  exact ⟨he,D,(hh.valid.rank D).symm.trans hd,a⟩

lemma exists_stoke (A : h.c.Cut Y) :
    ∃ x : Spigot Y, B.rank x.carrier = 1 ∧
      (Sleeve h → h.sal A →
        Tenant (g := h.gear) h.shelf (tUnit B.N) (h.c.wr A (tUnit B.N)) x) := by
  by_cases ok : Sleeve h ∧ h.sal A
  · obtain ⟨x,hx⟩ := Shop.issue ok.1.stock.ready h.c.unit_rank (h.shelf.wr ok.2 _)
    exact ⟨x,(ok.1.valid.rank x.carrier).symm.trans hx.dives.rank, fun _ _ => hx⟩
  · exact ⟨⟨tUnit B.N,0⟩,B.rank_unit,fun a b => (ok ⟨a,b⟩).elim⟩

/-- Issue on a payer's cut. Rank one even on failure. -/
def stoke (A : h.c.Cut Y) : Spigot Y := (exists_stoke h A).choose

lemma stoke_rank (A : h.c.Cut Y) : B.rank (stoke h A).carrier = 1 :=
  (exists_stoke h A).choose_spec.1

lemma stoke_tenant (hh : Sleeve h) {A : h.c.Cut Y} (ha : h.sal A) :
    Tenant (g := h.gear) h.shelf (tUnit B.N) (h.c.wr A (tUnit B.N)) (stoke h A) :=
  (exists_stoke h A).choose_spec.2 hh ha
end

universe u

namespace Calendar
variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {σ : Type}
variable {s : Station I} {O : Orchard σ} {H : Type} [AddCommGroup H]
  {S : Type u} {T J : Type}
variable {q : Calendar s h O H S T J}

lemma Setup.floats (hh : q.Setup) :
    ∀ᶠ i in s.U.f, ∀ E, (M.bench i).rank E = 1 → (q.annual.G i).Floats E := by
  filter_upwards [hh.sleeve] with i hi E he
  obtain ⟨D,hd,a⟩ := (hi.stock.ready.floats ((hi.valid.rank E).trans he)).absorb
  exact ⟨he,D,(hi.valid.rank D).symm.trans hd,a⟩


lemma Setup.coupon_stoke [CouponKit.{u}] (hh : q.Setup) {j B b} {x : Button M B}
    (hbid : q.Bid j B) (hb : O.Valid b)
    (hx : ∀ᶠ i in s.U.f, x i = stoke (h i) ((q.panel j b).on B i)) :
    q.Coupon j B b x := by
  apply (CouponKit.outcomes hh).full (F := fun i => tUnit (M.N i)) hbid hb
  filter_upwards [hh.sleeve, hbid.sal b hb, hx] with i hi ha he
  rw [he]
  exact stoke_tenant (h i) hi ha

variable (q)

/-- Reader earning criterion. For a passive trim reading a fee, with
ν-loss negligible at the pledge marker. No post needed for this marker. -/
def Listens : Prop :=
  ∀ (j B b m) (P F : Battery M) (t : ∀ i, Mor (P i) (cell B F i)) (x : Button M B),
    let goal := fun i => (q.lamps i).wr (q.annual.shelf j B b i) (F i)
    let paid := fun i => ((q.lamps i).eval.map (t i)).range
    q.Bid j B → q.Pledged B m → q.Heats j B → O.Live (q.z j B) b →
    (∀ᶠ i in s.U.f, (M.bench i).rank (F i) = 1 ∧ paid i ≤ goal i) →
    Tendsto (fun i => (q.lamps i).ν ((goal i).defect (paid i)) / s.unit m i)
      s.U.f (𝓝 0) →
    (∀ᶠ i in s.U.f, (q.annual.G i).Reads (F i) (t i) (x i)) →
      q.annual.Earns x j b

end Calendar

class WhistleKit : Prop where
  listens {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {σ : Type}
    {s : Station I} {O : Orchard σ} {H : Type} [AddCommGroup H]
    {S : Type u} {T J : Type} {q : Calendar s h O H S T J} :
    q.Reliable → q.Listens

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
