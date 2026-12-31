module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Quay
public import OAI.NumberTheory.Langlands.UFrame.Branch
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Back-hauling syndetic challenges

A challenge on the far side (many roles and an inventory to avoid) may
be met by replication of any flight meeting a suitable challenge here.

We assume here a finite kit bounding all flight tokens at home. The inventory
to avoid can then be taken to be the tokens in that kit satisfying the
buffer estimate of the far-side inventory; this part needs no fibre ultralimit.
For the syndetic sets themselves take the fibrewise ultralimit pointwise;
the same gap works since each relevant interval is finite.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter
open scoped Ac

variable {I J : Type} {U : UFrame I} {V : UFrame J}

/-- Answer a challenge with a stock of tokens. -/
def Answers (U : UFrame I) (r : Roles I) (A X : I → Tokens) : Prop :=
  (∀ᶠ i in U.f, Disjoint (A i) (X i)) ∧
    ∀ᶠ i in U.f, ∀ t ∈ X i, t.addr.role ∈ r i

lemma answers_flight {M : Machine I} {n} (φ : Flight M n)
    {r : Roles I} {A : I → Tokens} :
    Answers U r A φ.all ↔ φ.Free U r A :=
  ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.apart,h.roles⟩⟩

/-- Syndetic sets brought back along a branch. -/
def back (b : U.Branch V) (r : Roles J) : Roles I :=
  fun i => {n | ∀ᶠ j in (b.over i).f, n ∈ r j}

variable (b : U.Branch V) {r : Roles J}

lemma many_back (h : ManyRoles V r) : ManyRoles U (back b r) := by
  obtain ⟨k,h⟩ := h
  refine ⟨k, ?_⟩
  filter_upwards [b.eventually_iff.mp h] with i hi n
  by_contra! w
  have a : ∀ᶠ j in (b.over i).f, ∀ x ∈ Finset.Icc n (n+k), x ∉ r j :=
    (eventually_all_finset _).mpr fun x hx => Ultrafilter.eventually_not.mpr fun e => by
      obtain ⟨p,q⟩ := Finset.mem_Icc.mp hx
      exact (w x e p).not_ge q
  obtain ⟨j,p,q⟩ := (hi.and a).exists
  obtain ⟨x,hx,l,u⟩ := p n
  exact q x (Finset.mem_Icc.mpr ⟨l,u⟩) hx

lemma back_fwd {X : I → Tokens}
    (h : ∀ᶠ i in U.f, ∀ t ∈ X i, t.addr.role ∈ back b r i) :
    ∀ᶠ j in V.f, ∀ t ∈ X (b.base j), t.addr.role ∈ r j := by
  apply (b.assemble (P:=fun i j => ∀ t ∈ X i, t.addr.role ∈ r j)).mpr
  filter_upwards [h] with i hi
  exact (eventually_all_finset _).mpr hi

lemma back_challenge (K : I → Tokens) (g : ManyRoles V r)
    {B : J → Tokens} (h : RoleSpare V B) :
    ∃ d, ManyRoles U d ∧ ∃ A, RoleSpare U A ∧
      ∀ X, (∀ᶠ i in U.f, X i ⊆ K i) → Answers U d A X → Answers V r B (X ∘ b.base) := by
  obtain ⟨f,l,h⟩ := h
  let P (t : Token) := t.addr.role + f t.addr.n ≤ t.addr.n
  classical
  refine ⟨_, many_back b g, fun i => (K i).filter P, ?_, ?_⟩
  · exact ⟨f,l, Eventually.of_forall fun _ _ ht => (Finset.mem_filter.mp ht).2⟩
  rintro X x ⟨d,r⟩
  refine ⟨?_, back_fwd b r⟩
  filter_upwards [h,b.tendsto.eventually (x.and d)] with j h ⟨x,d⟩
  exact Finset.disjoint_left.mpr fun _ ht ha =>
    Finset.disjoint_left.mp d (Finset.mem_filter.mpr ⟨x ha,h _ ht⟩) ha


open Tide Emission

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
variable {x : Lot K I} {y : Lot K J}

/-- Cofinal against challenges on either side. -/
structure Paired {n : ℕ} (B : Bight x y)
    (R : Flight x.M n → Prop) (S : Flight y.M n → Prop) : Prop where
  left {r A} : ManyRoles x.U r → RoleSpare x.U A →
    ∃ φ ψ, R φ ∧ S ψ ∧ B.Copies φ ψ ∧ φ.Free x.U r A
  right {r A} : ManyRoles y.U r → RoleSpare y.U A →
    ∃ φ ψ, R φ ∧ S ψ ∧ B.Copies φ ψ ∧ ψ.Free y.U r A

/-- Plan-independent ability to replicate any washed pump and couple
its cube on valid buoys. -/
structure Mirror (B : Bight x y) (q : Policy x.M) (q' : Policy y.M) : Prop where
  branch : ∃ r : x.U.Branch y.U, r.base = B.g
  larger : ∀ᶠ j in y.U.f,
    (x.hedge.st.K (B.g j)).tokens ⊆ (y.hedge.st.K j).tokens
  replica (p : Skiff) {b} {P : p.Pumps x.M b} :
    p.Washed x.U q P →
    (∀ᶠ i in x.U.f, ∀ a, (P i).word a ⊆ (x.hedge.st.K i).tokens) →
    (p.wash P).Valid x.hedge.st p.x → Early x.hedge.st (p.wash P) →
    ∃ P' : p.Pumps y.M (b ∘ B.g), p.Washed y.U q' P' ∧ B.Copies (p.wash P) (p.wash P')

variable {B : Bight x y} {q : Policy x.M} {q' : Policy y.M}

theorem Mirror.paired (m : Mirror B q q') (p : Skiff)
    {R : Flight x.M p.n → Prop} {S : Flight y.M p.n → Prop}
    (v : ∀ φ, R φ → φ.Valid x.hedge.st p.x)
    (hx : p.Seeds x.hedge.st q R) (hy : p.Receives y.U y.hedge.st.K q' S) :
    Paired B R S := by
  obtain ⟨r,e⟩ := m.branch
  have g := r.tendsto
  rw [e] at g
  have left {d A} (hd : ManyRoles x.U d) (ha : RoleSpare x.U A) :
      ∃ φ ψ, R φ ∧ S ψ ∧ B.Copies φ ψ ∧ φ.Free x.U d A := by
    obtain ⟨b,P,mb,hp,z,h,E,f⟩ := hx hd ha
    obtain ⟨P',hp',c⟩ := m.replica p hp z (v _ h) E
    exact ⟨_,_,h,hy (mb.transfer g m.larger) hp',c,f⟩
  refine ⟨left, ?_⟩
  intro d A hd ha
  obtain ⟨d',hd',A',ha',k⟩ := back_challenge r (fun i => (x.hedge.st.K i).tokens) hd ha
  obtain ⟨φ,ψ,h,h',c,f⟩ := left hd' ha'
  obtain ⟨a,b⟩ := k _ (v _ h).setup.usage.valid ((answers_flight _).mpr f)
  refine ⟨_,_,h,h',c,?_,?_⟩
  · filter_upwards [a,c.same] with j d z; rw [z, ← e]; exact d
  · filter_upwards [b,c.same] with j d z; rw [z, ← e]; exact d

lemma escorts_of_pairs (a : Cuisine.Route x.M) (b : Cuisine.Route y.M)
    (pitch : ∀ w c, b.pitch w c → a.pitch w c)
    (pairs : ∀ w c, a.pitch w c →
      ∃ n, Paired (n:=n) B (a.Works w c) (b.Works w c)) :
    B.Escorts a b := by
  constructor
  · intro w c h d hd A ha
    obtain ⟨_,p⟩ := pairs w c h
    obtain ⟨_,_,f,g,v,e⟩ := p.left hd ha
    exact ⟨_,_,f.2,e,_,g,v⟩
  · intro w c h d hd A ha
    obtain ⟨_,p⟩ := pairs w c (pitch _ _ h)
    obtain ⟨_,_,f,g,v,e⟩ := p.right hd ha
    exact ⟨_,_,g.2,e,_,f,v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
