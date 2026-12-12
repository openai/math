module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Tate
public import OAI.NumberTheory.Transcendence.Modularity.EC.Degree
public import OAI.NumberTheory.Transcendence.Torsion.ZHat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing

/-- Specific elliptic curve input for the supersingular contribution.
An intermediate assembly node. -/
class CurveFacts : Prop where
  deg {k : Type} [Field k] [IsAlgClosed k]
    {E F : EC k} (f : E.Hom F) :
    f.HasDegree f.degree
  det {k : Type} [Field k] [IsAlgClosed k]
    {q p : Nat.Primes} [CharP k q.val] (h : p ≠ q)
    {E : EC k} (f : E.End) :
    LinearMap.det (f.tate p) = f.degree
  dvd_away {k : Type} [Field k] [IsAlgClosed k]
    {q p : Nat.Primes} [CharP k q.val] (h : p ≠ q)
    {E F : EC k} (f : E.Hom F)
    (hf : ∀ P, p.val • P = 0 → f.pt P = 0) :
    ∃ g : E.Hom F, p.val • g = f
  dvd_here {k : Type} [Field k] [IsAlgClosed k]
    {q : Nat.Primes} [CharP k q.val]
    {E : EC k} (ss : ∀ P : E.Pt, q.val • P = 0 → P = 0)
    (f : E.End) (hf : q.val ^ 2 ∣ f.degree) :
    ∃ g : E.End, q.val • g = f

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing
