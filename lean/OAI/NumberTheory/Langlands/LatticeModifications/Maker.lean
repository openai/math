module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Plains
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Dawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Baton

/-!
# Maker

A stocked Baton at a pitch lets us issue flights of any requested
length with fresh words. Paid sub-tuples are paid too.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Cuisine Sleeve Supply PIT Filter

private lemma lone {N : Ac.{0}} [Tensor N] {α : Type} [DecidableEq α]
    {b : Book N α} {p : b.Authorization} {k A v}
    (h : b.Twisted p k A v) (one : k = 1) : p A v := by
  cases h with
  | atom h => exact h
  | pair _ a b =>
    have := a.pos
    have := b.pos
    omega

variable {I : Type} {M : Machine I} {s : Station I} {x : Qty} {b : Baton M}
variable {m n : ℕ}

lemma Sleeve.Baton.Paid.subtuple {Y : Fin n → I → Tokens} {P : Battery M}
    {f : ∀ j, StepOp (Y j) P} (h : b.Paid s x f)
    (e : Fin m ↪ Fin n) : b.Paid s x (fun j => f (e j)) := by
  refine ⟨{ h.setup with
    disj := h.setup.disj.mono fun _ hc _ _ ne => hc (e.injective.ne ne)
    pay := fun _ => h.setup.pay _
    usage := h.setup.usage.mono (.of_forall fun _ _ ht => by
      obtain ⟨j, _, a⟩ := Finset.mem_biUnion.mp ht
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, a⟩) },
    fun _ => h.steps _, ?_⟩
  filter_upwards [h.runs] with i hr
  obtain ⟨v, u, a⟩ := hr
  refine ⟨fun j => v (e j), ⟨u.one, fun j => u.single _, fun j => ?_⟩, fun j => a _⟩
  obtain ⟨B, g, c, d⟩ := u.split (e j)
  exact ⟨B,g,c,fun _ ne => d _ (e.injective.ne ne)⟩

variable {P : ∀ i, Pump (M.R i) n 1}

lemma Cuisine.rolled_one (i : I)
    (pw : Pairwise (fun a b => Disjoint ((P i).word a) ((P i).word b)))
    (rk : ∀ a, (M.bench i).rank ((P i).spark a ()).carrier = 1)
    (q : ButtonPass (M.R i)) (h : ∀ a, q _ ((P i).spark a ())) :
    ∃ v, (Forge.mixer (fly (fun _ => 1) P).f i).Runs (M.bench i).rank v ∧
      ∀ j, q _ (v j) := by
  obtain ⟨_, v, u, a⟩ := rolled (k := fun _ => 1) i pw rk q h
  exact ⟨_, u, fun j => lone (a j) rfl⟩

variable {r : Roles I} {E : I → Tokens}

lemma Cuisine.Materials.paid (h : Materials s x none E (k := fun _ => 1) P)
    (l : Lanelet s r E) (supp : s.F.supports x) (nn : 0 ≤ x)
    (pay : ∀ᶠ i in s.U.f, ∀ a, b.allows i _ ((P i).spark a ())) :
    b.Paid s x (fly (fun _ => 1) P).f := by
  refine ⟨(h.valid supp nn l).setup, fun j => ?_, ?_⟩
  · filter_upwards [h.plan] with i p t ht
    obtain ⟨a, _, m⟩ := Finset.mem_biUnion.mp ht
    exact (p.chip a).steps rfl _ m
  filter_upwards [h.plan, h.rank, pay] with i p r ok
  exact rolled_one i p.disj r _ ok

lemma Sleeve.Baton.Stock.make
    (h : b.Stock s x) (l : Lanelet s r E)
    {word : I → Pin n 1 → Tokens}
    (plan : ∀ᶠ i in s.U.f, Plan (s.K i) s.F x none (E i) (word i)) :
    ∃ P : ∀ i, Pump (M.R i) n 1,
      (∀ i, (P i).word = word i) ∧ Materials s x none E (k := fun _ => 1) P ∧
        ∀ᶠ i in s.U.f, ∀ a, b.allows i _ ((P i).spark a ()) := by
  apply fit_panel (k := fun _ => 1) plan
  apply eventually_all.mpr
  intro a
  have u := l.toUsage.mono (plan.mono fun _ p => (p.chip a).inside)
  have z := h (fun i => word i a) { u with roles := .of_forall fun _ _ _ => trivial }
    (plan.mono fun _ p => ⟨(p.chip a).steps rfl, by
      simpa [mesh] using (p.chip a).width⟩)
  filter_upwards [z] with i zi
  exact ⟨_, zi.choose_spec.symm⟩

theorem Sleeve.Baton.Stock.flight
    (h : b.Stock s x) (stock : WellStocked s.U s.K s.F)
    (supp : s.F.supports x) (nn : 0 ≤ x) (n : ℕ)
    (many : ManyRoles s.U r) {A} (spare : RoleSpare s.U A) :
    ∃ φ : Flight M n, φ.Valid s x ∧ φ.Bright s ∧ φ.Free s.U r A ∧ b.Paid s x φ.f := by
  obtain ⟨l, o⟩ := stock.has_opening
  obtain ⟨j, reach, fresh⟩ := Blueprint.fresh_reaches o.1
    (o.2.mono fun _ h => h.has) many spare
  let q : Blueprint := ⟨n, x, none⟩
  have hk : ∀ᶠ i in s.U.f, 1 ≤ 1 ∧ 1 ≤ q.cap (l i).n :=
    (Eventually.of_forall fun _ => le_rfl).and
      ((q.tendsto_cap.comp o.1).eventually (eventually_ge_atTop 1))
  have ul := reach.lanelet (s := s) q
  obtain ⟨P, pw, m, pay⟩ := h.make ul (reach.plan (p := q) supp nn hk)
  refine ⟨_, m.valid supp nn ul, m.bright o reach.pocket ?_,
    m.free ul (fresh.mono fun _ h => h q), m.paid ul supp nn pay⟩
  filter_upwards [reach.cell (p := q) supp nn hk] with i a
  rw [pw]; exact a


namespace Cuisine

variable {t : Station I} {φ : Flight M n}

lemma Flight.First.enlarge (h : φ.First s) (e : AddRoom s t) :
    φ.First t := by
  rwa [First, ← e.eqU, ← e.eqK]

lemma Flight.Bright.enlarge (h : φ.Bright s) (e : AddRoom s t) :
    φ.Bright t := by
  refine ⟨h.1.enlarge e, ?_⟩
  rw [← e.eqU]
  exact h.2

/-- Issue fresh flights at the smaller station; use them at the larger one. -/
lemma AddRoom.flight (e : AddRoom s t) (h : b.Stock s x)
    (stock : WellStocked s.U s.K s.F) (supp : s.F.supports x) (nn : 0 ≤ x) (n : ℕ)
    (many : ManyRoles t.U r) {A} (spare : RoleSpare t.U A) :
    ∃ φ : Flight M n, φ.Valid s x ∧ φ.Valid t x ∧ φ.Bright t ∧
      φ.Free t.U r A ∧ b.Paid s x φ.f := by
  rw [← e.eqU] at many spare ⊢
  obtain ⟨φ,v,a,f,p⟩ := h.flight stock supp nn n many spare
  exact ⟨φ,v,v.enlarge e, a.enlarge e,f,p⟩

end Cuisine
end OAI.NumberTheory.Langlands.LatticeModifications
