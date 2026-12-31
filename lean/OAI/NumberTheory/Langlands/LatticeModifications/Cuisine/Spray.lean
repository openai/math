module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wet
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Slice
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Harbor

/-!
# Paying XP flights, from raw panel sparks

Completion of the panel interface for matching rays across a lens.
Here chip count is just **one**, even when the fee is nonzero. Use
the XP pledge directly, with appropriately marked chips in that case.

This differs from *booking* grids, for which we need pure-step
inventories, and use other buttons and other issuance criteria.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open Supply PIT

variable {I : Type} {M : Machine I} {s : Station I}

section

variable {D ι : Type} [AddCommGroup D] {o : Office M D} {k : Heading D ι}

lemma Flight.Valid.runs {n} {φ : Flight M n} {x g}
    (h : φ.Valid s x)
    (harbor : Harbor s o k)
    (walk : WalksFee s o.duo k x g φ.f) :
    φ.Runs s o k x g :=
  harbor.runs (fee := fare I x g) _ (h.setup' rfl rfl) walk

end

variable {punch : XP.Brand M} {o : Office M ℚ} {d b : ℕ} {a : ℚ}
variable {x : Qty} {g : ℚ} {E : I → Tokens} {mark : Option ℕ}
variable {P : ∀ i, Pump (M.R i) (d+1) 1}


theorem Materials.wet
    (h : Materials s x mark E (k := fun _ => 1) P)
    {r} (l : Lanelet s r E)
    (harbor : Harbor s o (XP.head s.F a))
    (pitch : XP.Pitch s b punch d a o.duo)
    (live : XP.Live s.F a x g)
    (mk : 0 < g → mark = some b)
    (ok : ∀ᶠ i in s.U.f, ∀ j, punch i g _ ((P i).spark j ())) :
    (wet s o a).Works x g (fly (fun _ => 1) P) := by
  have v := h.valid live.white.supports live.white.nonneg l
  refine ⟨live, wet_admits (v.runs harbor ?_) v⟩
  rw [← one_smul ℕ x, ← one_smul ℕ g]
  refine pitch _ x g one_pos live _ ⟨?_, v.setup.disj, v.setup.usage.spare.roleSpare⟩
  filter_upwards [h.plan, h.rank, ok] with i p r u
  exact (rolled (k := fun _ => 1) i p.disj r (XP.spark s b punch x g i)
    (fun j => ⟨(p.chip j).legal,(p.chip j).fits,(p.chip j).plain,
     by simpa [mesh] using (p.chip j).width,
     fun pos => (p.chip j).batch (mk pos), r j,u j⟩)).1

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
