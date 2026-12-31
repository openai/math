module

public import OAI.NumberTheory.Langlands.Law.Realizable

/-!
# Testing realizability portwise

Here a "port" means a bipartite shape consisting of parallel arrows.
Thus, for instance, a tuple of endomorphisms can be treated as a port by
forgetting the identification of source with target.

See `PortCriterion`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands

open scoped Ac

variable {A B C : Ac.{0}} {ι : Type}

/-- Rank observations of a tuple of parallel arrows. -/
def port [Abel B] [Tensor B] [Measured B] [Fintype ι] (p : Fmt B ι) (j : AF A B) :
    ℝ × ℝ × (Fmt A ι → ℝ) :=
  (len B p.src, len B p.tgt, fun q => (len B).rk (Fmt.pair (tensorBi B) p (q.map j)))

/-- Observations which can be realized to finite accuracy. -/
def AdmissiblePort (A : Ac.{0}) [Abel A] [Tensor A] [Measured A] [Fintype ι]
    (x y : ℝ) (r : Fmt A ι → ℝ) : Prop :=
  (x, y, r) ∈ closure (Set.range (fun p : Fmt A ι => port p (AF.id A)))

/-- Arrow ranks should be invariant under split epi on input and split mono on output. -/
structure RespectsSplit (r : ∀ {X Y : C}, Mor X Y → ℝ) : Prop where
  pre : ∀ {Z X Y} {p : Mor Z X} {i : Mor X Z}, i ≫ₐ p = aid X →
    ∀ f : Mor X Y, r (p ≫ₐ f) = r f
  post : ∀ {X Y Z} {i : Mor Y Z} {p : Mor Z Y}, i ≫ₐ p = aid Y →
    ∀ f : Mor X Y, r (f ≫ₐ i) = r f

/-- Local-to-global criterion for compatible laws. -/
class PortCriterion : Prop where
  /-- Restricting a realizable law to a port. -/
  admissible {A C : Ac.{0}} [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
      {L : TLaw C A} (h : Realizable L) {n : ℕ} (p : Fmt C (Fin n)) :
    AdmissiblePort A (L.mass p.src) (L.mass p.tgt) (fun q => L ⟨n, p, q⟩)
  /-- To realize an internal law it suffices to realize each port of endomorphisms. -/
  of_endo {A C : Ac.{0}} [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
      (S : ActionA C A) (r : ∀ {X Y : C}, Mor X Y → ℝ) (hs : RespectsSplit r)
      (hp : ∀ (X : C) (n : ℕ) (f : Fin n → Mor X X),
        AdmissiblePort A (r (aid X)) (r (aid X))
          (fun q => r (Fmt.pair S ⟨X, X, f⟩ q))) :
    Compatible S (internal S r)

end OAI.NumberTheory.Langlands.Law

