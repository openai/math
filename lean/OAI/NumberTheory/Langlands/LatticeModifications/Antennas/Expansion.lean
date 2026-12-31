module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Plain

/-! # Enlarging the seed region alone -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Supply PIT Emission Filter Probe

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
variable {U : UFrame I} {F : Face} {m : S.Records}

/-- Change only the seed working-space region. -/
structure Expansion (x : Years K S) (U : UFrame I) where
  room : ∀ i, (x i).bench.S.Region
  le : ∀ᶠ i in U.f, (x i).regionSeed ≤ room i

namespace Expansion

variable (r : Expansion x U)

abbrev plus : Years K S :=
  fun i => { x i with regionSeed := r.room i }

abbrev refl (x : Years K S) (U : UFrame I) : Expansion x U :=
  ⟨fun i => (x i).regionSeed,.of_forall fun _ => le_rfl⟩

variable [Serre.Available.{0}]

lemma valid {v} : (r.plus.garden U F m).Grown v ↔ (x.garden U F m).Grown v :=
  ⟨fun h => ⟨h.usage,h.width,h.bound⟩,fun h => ⟨h.usage,h.width,h.bound⟩⟩

lemma legal {v w} {e : Shoot (x.machine m) v w} (h : (x.garden U F m).Legal e) :
    (r.plus.garden U F m).Legal e :=
  ⟨h.width,(h.supports.and r.le).mono fun _ i => i.1.mono i.2,h.accepts⟩

abbrev push : (net x U F m).Map (net r.plus U F m) where
  obj v := ⟨v.val,r.valid.mpr v.property⟩
  map e := ⟨e.shoot,r.legal e.legal⟩

abbrev back (v : (net r.plus U F m).Obj) : (net x U F m).Obj :=
  ⟨v.val,r.valid.mp v.property⟩

variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
variable {H : Heart}

/-- Pull a pole back to the smaller seed space. The fee at v is literally
the fee in the expansion at the image vertex (same grain). -/
abbrev base (p : Pole r.plus U F m d s H) : Pole x U F m d s H where
  dial := p.dial
  via := p.via

abbrev contact (p : Pole r.plus U F m d s H) : Contact (r.base p).log p.log :=
  Contact.direct r.push p.log

variable {δ : house x U F m ⟶ house r.plus U F m}

lemma audible [PricingAPI] [PrismLaw]
    (l : Linked δ r.push) (sy : Sunny s)
    (hx : Powered x U F m) (hy : Powered r.plus U F m)
    {p : Pole r.plus U F m d s H} (h : p.Lit) :
    Audible δ (r.contact p) :=
  Linked.audible (a := r.base p) (b := p) l sy hx hy h h
    (straight_yoke r.push p.log)

end Expansion

lemma linked_id [Serre.Available.{0}] : Linked (𝟙 (house x U F m)) (.id _) :=
  ⟨fun _ _ => .refl _,⟨(pos x U F m).postIso (DMap.hId _)⟩,fun _ => rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
