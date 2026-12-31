module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Recovery
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Trim
import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Both
import OAI.NumberTheory.Langlands.LatticeModifications.AnchorBoard
import OAI.Combinatorics.Langlands.GapSup

/-!
# The displacement length, read on arrays

If the bill forms at the given price, its rank is the supremal
payment in our normalization. Precisely, there are Quay arrays
earning any strictly smaller bound, and for any strictly larger
bound all Quay arrays (under fixed budgets and tiers) stay below it.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

namespace Anchor
open Filter
variable {a : S.QuakeShape}


variable {b : Banner l a} {K : Set S.clock.Color} {R : ℝ}

variable [GenericKit.{0}] [Serre.Available.{0}]
  {L : LabelKit} {A : RateAtlas L}
variable {n : Bower l a} {m : Mode n} {f : Fleet A p}
  {M j t : ℝ} {Ω : Plaque S}

open _root_.Topology
namespace Episode

open Combinatorics.Langlands

variable {e : Episode I l a}
  {T : f.Round I} {h : T.Valid e.r e.U e.A}
  {P : e.press T b} {v : Viewport e.U}



def band (e : Episode I l a) (k : ℕ) (b : Banner l a) (t : ℝ) (Ω : Plaque S) :
    Set (Σ i, e.r.poses e.A i) :=
  {x | e.r.Quay e.A k x.1 x.2 ∧ x.2.Linked b.x b.z b.w t Ω}

variable (hv : ∀ i, v.width i = 1) {k : ℕ}
include hv

omit [GenericKit] [Serre.Available] in
lemma bands :
    e.field v b t Ω = ⋃ k, e.U.sees (e.band k b t Ω) := by
  ext x
  simp only [field,Station.inlet,Set.mem_inter_iff,Station.mem_home,
    Set.mem_iUnion,← exists_and_right]
  refine exists_congr fun k => ?_
  simp only [hv,one_mul]
  exact eventually_and.symm

private lemma payment_limit
    {s : ∀ i, Finset (e.r.poses e.A i)} {x : _}
    (q : (e.c T).Quote v (e.band k b t Ω) (j*t) x s) :
    Tendsto (fun i => e.payment (T.stage S) (j*t) i (s i)) e.U.f (𝓝 (rk x)) := by
  apply q.shows.tendsto.congr'
  filter_upwards [v.wide (j*t)] with i hi
  unfold Capsule.trays Capsule.item
  simp only [hv,one_mul] at hi ⊢
  rw [stack_tail _ ((e.c T).cut i) hi]
  simp only [Sound.scale,hv,one_mul]
  rfl


variable (g : e.HasBill T h v b t Ω j)
include g

lemma payment_upper (k : ℕ) (B : ℝ) {r : ℝ}
    (lt : rk (e.bill T h v b t Ω j) < r) :
    ∀ᶠ i in e.U.f, ∀ s, e.Accepts (T.stage S) b Ω t k B i s →
      e.payment (T.stage S) (j*t) i s < r := by
  classical
  by_contra! miss
  let s i := Classical.epsilon fun s => e.Accepts (T.stage S) b Ω t k B i s ∧
    r ≤ e.payment (T.stage S) (j*t) i s
  have bad : ∀ᶠ i in e.U.f, e.Accepts (T.stage S) b Ω t k B i (s i) ∧
      r ≤ e.payment (T.stage S) (j*t) i (s i) := by
    filter_upwards [miss] with i hi using Classical.epsilon_spec hi
  have ok : (e.c T).ListOK e.U (e.band k b t Ω) s :=
    ⟨⟨B,bad.mono fun _ p => p.1.budget⟩,
      bad.mono fun _ p _ hx => ⟨p.1.quay _ hx,p.1.link _ hx⟩⟩
  obtain ⟨x,q⟩ := ok.has_quote h v (j*t)
  have sub : e.U.sees (e.band k b t Ω) ⊆ e.field v b t Ω := by
    rw [bands hv]
    exact Set.subset_iUnion (fun k => e.U.sees (e.band k b t Ω)) k
  have le := q.le (g.forms.covers.subdomain sub)
  exact lt.not_ge ((ge_of_tendsto (payment_limit hv q) (bad.mono fun _ w => w.2)).trans
    (rk_mono le))

lemma payment_lower [e.U.CI] (pos : 0 ≤ j*t) {r : ℝ}
    (lt : r < rk (e.bill T h v b t Ω j)) :
    ∃ k B, ∀ᶠ i in e.U.f, ∃ s, e.Accepts (T.stage S) b Ω t k B i s ∧
      r < e.payment (T.stage S) (j*t) i s := by
  let D k := e.U.sees (e.band k b t Ω)
  have o k : IsOpen (D k) := (e.U.isClopen_sees _).isOpen
  have mono : Monotone D := fun _ _ l => e.U.sees_mono fun _ a => ⟨a.1.mono l,a.2⟩
  let x k := (e.Surf T h v).env (D k) (fun _ => j*t)
  have form k : (e.c T).Sold h v (e.band k b t Ω) (j*t) (x k) :=
    OrderSheet.forms_of_covers (Soft.const (o k) _) (g.forms.covers.subdomain (by
      change D k ⊆ e.field v b t Ω
      rw [bands hv]; exact Set.subset_iUnion D k))
  have high : ∃ k, r < rk (x k) := by
    by_contra! all
    have bd k : gap (x k) ⊥ ≤ r := by simpa [gap] using all k
    have res := (OrderSheet.gap_iUnion _ (Snapshot.completeThrough _) o mono pos
      (fun k => ⟨_,(form k).covers,bd k⟩)).2
    rw [show (⋃ k, D k) = e.field v b t Ω from (bands hv).symm] at res
    apply lt.not_ge
    change gap (e.bill T h v b t Ω j) ⊥ ≤ r at res
    simpa [gap] using res
  obtain ⟨k,hk⟩ := high
  obtain ⟨s,y,q,err⟩ := Capsule.Sold.approx (form k) (sub_pos.mpr hk)
  have hy : r < rk y := (sub_lt_sub_iff_left _).mp ((sub_rk_le_gap (x k) y).trans_lt err)
  obtain ⟨B,hB⟩ := q.card
  refine ⟨k,B,?_⟩
  filter_upwards [hB,q.sub,(payment_limit hv q).eventually (lt_mem_nhds hy)] with i hi mem lt'
  exact ⟨s i,⟨hi,fun _ hx => (mem _ hx).1,fun _ hx => (mem _ hx).2⟩,lt'⟩

end Episode
end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
