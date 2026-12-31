module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Flight
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Endorsed.Exchange
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Loads
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Arming a flight

A valid flight supplies launch geometry. In particular its passive steps
along edges imply region support for *all* walks of the motion; performing
must use passive operations, not just the general active operators of an
endorsement.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Flight.Valid

open PIT Supply Cube Filter
open scoped Ac

variable {n : ℕ}

private lemma steps {v w : Vtx n} (h : v ≤ w)
    (P : ∀ a : Vtx n, a ≤ w → Prop) (id : P w le_rfl)
    (step : ∀ a b (e : Edge a b) (f : b ≤ w), P b f → P a (e.le.trans f)) :
    P v h := by
  induction k : codim v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    obtain rfl|ne := eq_or_ne v w
    · exact id
    obtain ⟨j,n⟩ := Function.ne_iff.mp ne
    obtain ⟨t,r⟩ : v j = false ∧ w j = true := by
      have := h j
      revert n this; cases v j <;> cases w j <;> simp
    let b := Function.update v j true
    have e : Step v b j := ⟨t,Function.update_self ..,fun _ n => (Function.update_of_ne n ..).symm⟩
    have f : b ≤ w := fun l => by
      obtain rfl | n := eq_or_ne l j
      · rw [r,e.tgt]
      · rw [← e.same l n]; exact h _
    exact step _ _ e.edge f (ih _ (by have := e.edge.codim; omega) f rfl)


variable {I D ι : Type} {M : Machine I}
variable {φ : Flight M n} {s : Station I} {u : Qty}
variable (h : φ.Valid s u)
include h

lemma uses (r : Region M) {v w} (l : v ≤ w) :
    (φ.path l).Uses s.U r := by
  filter_upwards [h.sound,h.performs] with i a b j _ _
  change (Guard.ofRegion r).accepts i ((φ.q i).walk j l)
  have c := Guard.coherent_ofRegion (i := i) r
  refine steps l (fun v f => (Guard.ofRegion r).accepts i ((φ.q i).walk j f)) ?_ ?_
  · rw [a.id]; exact (c.id _).ofEq _
  intro v k e f t
  rw [← a.seq j e.le f]
  refine c.seq ?_ t _
  obtain ⟨g,p⟩ := b v k e
  rw [Hop.walk, p]
  apply Guard.accepts_regrade
  exact ((M.bench i).s.supports_passive ..).seq ((M.bench i).s.supports_passive ..)

lemma launch_all (d : D) :
    (φ.launch u d).all =ᶠ[s.U.f] φ.all := by
  filter_upwards [h.gain] with i g
  change Finset.univ.biUnion (fun v => undeg ((φ.q i).gain v)) = _
  simp only [g, undeg_deg]
  refine le_antisymm (Finset.biUnion_subset.mpr fun v _ => φ.fill_sub v i) ?_
  have t : fill φ.Y ⊤ i = φ.all i := by simp [fill,all,full]
  rw [← t]
  exact Finset.subset_biUnion_of_mem (fun v => fill φ.Y v i) (Finset.mem_univ ⊤)

omit h

variable [AddCommGroup D] {e : Edict M D ι} {o : Office M D}

lemma launch_ok {d} {r} (v : φ.Valid e.st u)
    (guard : e.guard = .any _)
    (admit : ∀ fee (q : Motion M n), o.endorsed e.st e.st.Open e.head fee q → e.motion fee q)
    (yes : o.endorsed e.st e.st.Open e.head (fare I u d) φ.q)
    (roles : ∀ᶠ i in e.st.U.f, ∀ t ∈ φ.all i, t.addr.role ∈ r i)
    (box) :
    (φ.launch u d).OK e r box where
  sound := by
    filter_upwards [v.sound,v.gain,v.widths] with i a b c
    refine ⟨a,fun z => ?_⟩
    dsimp only [launch]
    erw [b,undeg_deg]
    exact ⟨rfl,c z⟩
  width := v.setup.approaches
  usage := by
    have t : Usage e.st.U e.st.K e.st.F r φ.all :=
      { v.setup.usage with roles }
    exact t.mono <| (v.launch_all d).mono fun i eq => eq.le
  support := v.uses box
  guard _ := by rw [guard]; exact .of_forall fun _ _ _ _ => trivial
  motion q eq := admit _ q (yes.exchange eq)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Flight.Valid
