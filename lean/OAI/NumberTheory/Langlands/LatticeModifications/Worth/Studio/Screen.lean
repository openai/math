module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Studio.Filter
public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Sleeve

/-!
# The pair detector packets

Two strip tests, allowing one unary toll. On the shifted test,
also require purity for the unshifted ticket; use *its* price for
the rectangular test. The shifted improvement is then visible
even on the same rectangular requests.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Filter _root_.Topology Set PIT Custodian Supply Wall Pillar

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {s : Spire l}
  {u : EaglePath s} {Ω : Mask S}
  {K : LabelKit} {R : RateAtlas K}
  {I : Type} {M : Machine I} {lm : Lamps M} {h : Holders lm} {b : Books h.gears}
  {H : Fleet R p} {t : Terrain l y}

namespace Studio
variable [Vent]
  {σ : Summit u Ω} {k : Crown u.D}
  {P : Parade H t b} {r : PIT.Station I} {D : Deck r.U}
  {paint : Paint S r} {z : Booklet h b s.Pair}
  (st : Studio σ k P r D paint z)

open Airspace Dispatch

variable {st} {a : Mask S}

lemma showing {c d t : s.Pair → ℝ} (low : st.Scan a c) (high : st.Scan a d)
    (small : Small t) (eq : d ⊔ t = c + t) :
    Show r D z c t := by
  classical
  intro C ε pe
  obtain ⟨_,align,use⟩ := low
  obtain ⟨_,_,use'⟩ := high
  obtain ⟨_,read,u⟩ := use C ε pe align
  obtain ⟨_,read',u'⟩ := use' C ε pe align
  obtain ⟨X,x,px⟩ := read.boxes
  obtain ⟨Y,y,py⟩ := read'.boxes
  refine ⟨X ∪ Y, fun B hb => (Finset.mem_union.mp hb).elim (x B) (y B), ?_⟩
  intro f pf bf pay
  have sm : Small f := ⟨pf,bf⟩
  have paidX : Pays X f := fun _ m => pay _ (Finset.mem_union_left Y m)
  have paidY : Pays Y f := fun _ m => pay _ (Finset.mem_union_right X m)
  have le : d ≤ c + t := eq ▸ le_sup_left
  have h := u f sm (px paidX)
  have h' := u' _ (sm.add small) (fun b m y hy =>
    (le y).trans (add_le_add (py paidY b m y hy) le_rfl))
  have tl : t ≤ f + t := le_add_of_nonneg_left pf
  filter_upwards [h,h'] with i h h' A ok hc
  rw [sup_add, ← eq, sup_comm d, ← sup_assoc, sup_eq_left.mpr tl]
  exact ⟨h _ ok hc, h' _ ok hc⟩

variable (st) [Roofs] [VentLaw] [Campaign.HaveLandings]
include st

lemma stage : Dispatch.Stage r D (σ.eagle k) z := by
  intro j pj f hf side g hg
  have v := st.turn.valid
  obtain ⟨_,_,b⟩ := v.toll_bounded hg.mem side
  have sm : Small ((σ.eagle k).toll side g) := ⟨v.toll_nonneg hg side,_,b⟩
  have mem : (σ.eagle k).via side g ∈ σ.O.costs :=
    (v.usable.road side 0 0 (fun _ _ => ⟨le_rfl,le_rfl⟩)).mem hg.mem
  filter_upwards [st.scans pj hf.mem, st.scans pj (σ.O.costs.add_mem hf.mem mem),
    v.coupon_via pj hf.mem hg side] with x lo hi eq a
  exact showing (lo a) (hi a) sm (eq a)

end Studio
end OAI.NumberTheory.Langlands.LatticeModifications.Worth
