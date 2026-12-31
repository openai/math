module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Slip
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Voucher

/-!
# Full-band slip campaign
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Emission

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {S : Script}
  {q : Film l K S}
variable [Serre.Available.{0}] {D : Depot K}

namespace Tariff

open Travel Lab _root_.CategoryTheory Filter Topology

variable {V : UFrame J}
  {M : Type*} {R : Script} {x : Year K R} {b : U.Branch V} {m : J → M}
  {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {W : J → ℝ}
  {d : q.Dials} {a : q.Tariff D} {e : x.Buttons}
  {k : Hitch M x q.year} {α : k.Guide} {r : ℝ}
  {i : (R.theme I).Pad U}

structure Stand (a : q.Tariff D) (α : k.Guide) (e : x.Buttons) (d : q.Dials) (s : ℕ → ℕ)
    (A : (R.theme I).Patch) (c F : Face) (b : U.Branch V) (m : J → M)
    (T : J → Terrain l y) (W : J → ℝ) (rate : Face → ℝ) : Prop where
  ne : c.Nonempty
  finale : q.Finale ⊤ ⊤ (fun _ => e) d s A F T W (convey k b m W) rate
  ready : α.Ready (staged b) (m ∘ Sigma.fst) (W ∘ Sigma.fst)
  uniform : a.Uniform V c F T W

namespace Stand

variable {rate : Face → ℝ} {A : (R.theme I).Patch} (h : a.Stand α e d s A c F b m T W rate)
include h

lemma counter : a.Counter ⊤ ⊤ (fun _ => e) d s A c F T W (convey k b m W) rate :=
  ⟨h.finale, h.uniform.pocket, h.ne⟩

lemma slip (hi : A.Apt c F i) : a.Slip α e d s c F b m T W i (rate c) :=
  ⟨h.ready, h.counter.receipt hi⟩

end Stand
end Tariff
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
