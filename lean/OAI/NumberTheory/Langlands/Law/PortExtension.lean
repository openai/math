module

public import OAI.NumberTheory.Langlands.Law.Split

/-!
# Port test with restricted coefficients

A local-to-global criterion stronger than the `of_endo` clause of
`PortCriterion`: when working with a smaller coefficient range, the global
conclusion gives existence of a realizable extension.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

variable {A B C D : Ac.{0}} {ι : Type}

def PortOver [Abel A] [Tensor A] [Measured A] [Fintype ι] (j : AF B A)
    (x y : ℝ) (r : Fmt B ι → ℝ) : Prop :=
  (x, y, r) ∈ closure (Set.range (fun p : Fmt A ι => port p j))

class PortExtension : Prop where
  extend {A B C D : Ac.{0}} [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
      (j : AF B A) (u : B) (e : IsoA (j u) (tUnit A))
      (H : BiAF C B D) (r : ∀ {X Y : D}, Mor X Y → ℝ) (hr : RespectsSplit r)
      (hp : ∀ (X : C) (n : ℕ) (f : Fin n → Mor X X),
        PortOver j (r (aid (H X u))) (r (aid (H X u)))
          (fun q => r (Fmt.pair H ⟨X, X, f⟩ q))) :
    ∃ L : TLaw C A, Realizable L ∧ ∀ t, L.pullCoeff j t = r (t.pair H)

variable [Abel A] [Tensor A] [Measured A] [TensorMeasured A]

theorem compatible_of_port [PortExtension]
    (S : ActionA C A) (r : ∀ {X Y : C}, Mor X Y → ℝ) (hs : RespectsSplit r)
    (hp : ∀ (X : C) (n : ℕ) (f : Fin n → Mor X X),
      AdmissiblePort A (r (aid X)) (r (aid X))
        (fun q => r (Fmt.pair S ⟨X, X, f⟩ q))) :
    Compatible S (internal S r) := by
  refine ⟨?_, hs.balanced_internal S⟩
  obtain ⟨L,hL,h⟩ := PortExtension.extend (AF.id A) (tUnit A)
    (IsoA.refl _) S.toBiAF r hs (fun X n f => by
      have eq : r (aid (S X (tUnit A))) = r (aid X) :=
        hs.sq (S.unit X) (S.unit X) (by simp)
      rw [eq]
      exact hp _ _ _)
  rw [← show L = internal S r from funext h]
  exact hL



omit [TensorMeasured A] in
theorem Realizable.port_over {L : TLaw C A} (h : Realizable L) {n : ℕ}
    (p : Fmt C (Fin n)) (j : AF B A) :
    PortOver j (L.mass p.src) (L.mass p.tgt) (fun q => L.pullCoeff j ⟨n,p,q⟩) := by
  let g (x : Check C A → ℝ) :=
    (x (.tail p.src), x (.head p.tgt), fun q : Fmt B (Fin n) =>
      x (.test ⟨n,p,q.map j⟩))
  have hg : Continuous g :=
    (continuous_apply _).prodMk ((continuous_apply _).prodMk
      (continuous_pi fun _ => continuous_apply _))
  have hm : Set.MapsTo g
      (Set.range fun P : BiChart C A => P.eval (AF.id A))
      (Set.range fun p : Fmt A (Fin n) => port p j) := by
    rintro _ ⟨P,rfl⟩
    exact ⟨P.fmt p, rfl⟩
  exact hm.closure hg h

theorem portCriterion_of_extension [PortExtension] : PortCriterion where
  admissible h _ p := h.port_over p (AF.id _)
  of_endo := compatible_of_port

end OAI.NumberTheory.Langlands.Law

