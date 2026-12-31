module

import OAI.NumberTheory.Langlands.LatticeModifications.Equity
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SailWide
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Vital
public import OAI.NumberTheory.Langlands.LatticeModifications.Radiant
import OAI.NumberTheory.Langlands.LatticeModifications.Jubilee

/-!
# Unary wide law on a radiant census
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall Campaign Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {c : Census}

open FieldSetup.Scope

private lemma wide {I : Type} (U : UFrame I) [U.CI] (g : I → ℝ) :
    ∃ v : Viewport U, Tendsto v.width U.f atTop ∧ g ≤ v.width := by
  obtain ⟨k,hk⟩ := UFrame.CI.exists_tendsto U
  let w i := max (g i) (max 1 (k i : ℝ))
  have pos (i) : 0 < w i := lt_max_of_lt_right (lt_max_of_lt_left one_pos)
  refine ⟨.ofWidth U w pos, ?_, fun _ => le_max_left ..⟩
  exact tendsto_atTop_mono (fun _ => (le_max_right ..).trans (le_max_right ..))
    (tendsto_natCast_atTop_atTop.comp hk)

lemma sail_levy [WarrantLaw.{0,0}] {I : Type} {U : UFrame I} {y}
    {A : Type} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
    (hc : c.Basic) (rad : c.Radiant)
    {r : Station I l y} {a} {P} {v} {E : Surface (U.Sky (r.poses a)) A}
    (h : r.Uncapped U a P v E) (fit : ∀ i ∈ a.slots, (r.v0.quake i).InSeason)
    (unary : a.slots.card = 1) :
    ∃ z, E.Covers z (r.Abroad U a) (fun _ => 1) ∧ gap z ⊥ ≤ r.s0.wage r.x P a := by
  obtain ⟨g,G,D,k,hk,fits⟩ := Census.issue hc r.v0 _ fit
  obtain ⟨X,hx⟩ := k.nonempty
  obtain ⟨f,pass,matched⟩ := rad.lens hk X hx G r.v0 r.s0 r.x P a fits (fun i =>
    h.valid.legal _ (G.views.mem i))
  let L := k.price X hx (g.split (G.fresco r.s0 r.x P a))
  have law : (k.lamp X (G.tags r.v0)).LongWarrant r a v E (G.watcher _) G.views L :=
    ⟨rad.proper hk fits X,rad.long hk fits X,f,pass,
      h.vital (G.sees _) matched unary⟩
  have form := law.rich.forms (.const (r.isOpen_abroad ..) 1)
  refine ⟨_,form.covers,?_⟩
  have weak : L ∈ X.farm.special.gd.weak := k.price_weak X hx G h.valid P
  have tail := law.tail weak (by rw [sub_self]; exact zero_mem _) 1
  have gap' := tail.gap_le zero_le_one
    ((form.lower zero_le_one).eq (E.forms_free (fun _ _ => sub_self _ |>.le))).le
  rw [one_mul] at gap'
  have cost : r.s0.sigma a * (k.crop X).gross L = r.s0.wage r.x P a :=
    k.price_cost X hx G _ _ _ _ G.views
  exact gap'.trans_eq cost

variable [GenericKit.{0}] [Serre.Available.{0}] [WarrantLaw.{0,0}]
  {K : LabelKit} {R : RateAtlas K} {H : Fleet R p}

lemma Census.Radiant.sailWide (rad : c.Radiant) (hc : c.Basic) (vital : H.Vital.{0} l) :
    H.SailWide l Quake.InSeason := by
  intro I U _ y r C _ _ _ _ _ _ _ _ _ D a mem valid fit unary hv g
  obtain ⟨v,width,bound⟩ := wide U g
  obtain ⟨z,covers,gap'⟩ := sail_levy hc rad ((vital r D mem v ⊤ valid hv).2 width) fit unary
  exact ⟨v,.of_forall bound,z,covers,by simpa [gap] using gap'⟩

end OAI.NumberTheory.Langlands.LatticeModifications
