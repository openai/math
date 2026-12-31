module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Tune.MatchAtom

/-! Budgets and payments. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

open Relator

lemma short_iff {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (f : A ≃+ B) {P : A → Prop} {Q : B → Prop} (h : ∀ x, P x ↔ Q (f x))
    {n} {x : A} : Short P n x ↔ Short Q n (f x) := by
  constructor
  · exact fun p => p.map f fun _ => (h _).mp
  · intro p
    rw [← f.symm_apply_apply x]
    exact p.map f.symm fun y q => (h _).mpr (by rwa [f.apply_symm_apply])

namespace Tune
variable [Points k] [Points l] {e : Retag k l} {neg : Bool}
  (t : Tune e neg) {R S : CommAlgCat.{0} k}

def Vendor (b : Budget R) (n : ℕ) :=
  {a : BillAtom k n // ⟨n,a⟩ ∈ b.atoms}

structure Prices (b : Budget R) (c : Budget (e.al R)) : Prop where
  cost : c.cost = e.cost b.cost
  bound : b.bound = c.bound
  length : b.length = c.length
  vendor (n) : BiTotal (fun (x : Vendor b n) (y : Vendor c n) => t.Matches x.1 y.1)

lemma prices_bi : BiTotal (t.Prices (R := R)) := by
  constructor
  · intro b
    choose v g using fun n (x : BillAtom k n) => t.atoms x
    refine ⟨⟨e.cost b.cost, (fun p => ⟨p.1,v p.1 p.2⟩) '' b.atoms, b.finite.image _,
      b.bound, b.nonneg, b.length⟩, rfl, rfl, rfl, fun n => ⟨?_,?_⟩⟩
    · exact fun x => ⟨⟨_,⟨_,x.2,rfl⟩⟩, g _ _⟩
    · rintro ⟨y,⟨m,x⟩,h,z⟩
      cases z
      exact ⟨⟨x,h⟩,g _ _⟩
  · intro c
    choose v g using fun n (y : BillAtom l n) => t.atoms' y
    refine ⟨⟨e.cost.symm c.cost, (fun p => ⟨p.1,v p.1 p.2⟩) '' c.atoms, c.finite.image _,
      c.bound, c.nonneg, c.length⟩, rfl, rfl, rfl, fun n => ⟨?_,?_⟩⟩
    · rintro ⟨x,⟨m,y⟩,h,z⟩
      cases z
      exact ⟨⟨y,h⟩,g _ _⟩
    · exact fun y => ⟨⟨_,⟨_,y.2,rfl⟩⟩,g _ _⟩

namespace Prices
variable {t} {b : Budget R} {c : Budget (e.al R)}

private lemma allows_iff {f : R ⟶ S} {d : Deco S} {r p} :
    b.Allows f d r p ↔ ∃ (n : ℕ) (a : Vendor b n) (z : LCQ S) (m : ℕ) (p' : Phi S),
      ‖z‖ ≤ b.bound ∧ 0 < m ∧ Budget.CoordCost b.cost a.1 f d p' ((m * r)^2) ∧
      p = z • ((m : ℚ)⁻¹ • p') :=
  ⟨fun ⟨n,a,z,m,p,h,x⟩ => ⟨n,⟨a,h⟩,z,m,p,x⟩, fun ⟨n,a,z,m,p,x⟩ => ⟨n,a.1,z,m,p,a.2,x⟩⟩

variable (h : t.Prices b c)
include h

lemma valid (d) : b.Valid (e.deco d) ↔ c.Valid d := by
  unfold Budget.Valid
  rw [h.cost]
  exact e.cost_valid ..

variable (f : R ⟶ S) (d : Deco (e.al S))

lemma allows (r p) : b.Allows f (e.deco d) r p ↔ c.Allows (e.via f) d r (t.pi S p) := by
  rw [allows_iff,allows_iff, h.bound,h.cost]
  refine exists_congr fun n => (h.vendor n).rel_exists fun a y g =>
    exists_congr fun z => exists_congr fun m => ex_of (t.pi S).surjective fun p' =>
      and_congr .rfl (and_congr .rfl (and_congr (g.coordCost ..) ?_))
  rw [← map_smul, ← t.lcq]
  exact (t.pi S).injective.eq_iff.symm

lemma pays (p r) : b.Pays f (e.deco d) p r ↔ c.Pays (e.via f) d (t.pi S p) r := by
  unfold Budget.Pays
  rw [h.length]
  exact and_congr .rfl (short_iff (t.pi S).toAddEquiv (h.allows f d r))

end Prices
end Tune

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
