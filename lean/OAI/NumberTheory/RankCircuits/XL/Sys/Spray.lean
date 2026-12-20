module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Tide
public import OAI.NumberTheory.RankCircuits.XL.Sys.Torsion
public import OAI.NumberTheory.RankCircuits.XL.Auto.Batch
import OAI.NumberTheory.RankCircuits.XL.Gal.Color

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Auto Module

variable {p : Primes} {M : Type} [AddCommGroup M] [Module ℤ_[p] M]

lemma Spills.envelope {S : Submodule ℤ_[p] M} (h : Spills S) {x : M} (hx : x ∈ S) :
    ∃ y ∈ Wave.over (QL p) S, y 1 = x := by
  have := h.injective
  obtain ⟨f,hf⟩ := Module.Injective.extension_property ℤ_[p] S ℤ_[p] (QL p)
    (Algebra.linearMap _ _) (Gal.ink_injective p)
    (LinearMap.toSpanSingleton _ _ ⟨x,hx⟩)
  have hh : f 1 = ⟨x,hx⟩ := by
    simpa [LinearMap.toSpanSingleton_apply] using DFunLike.congr_fun hf 1
  exact ⟨⟨S.subtype.comp f⟩, fun z => (f z).property, congrArg Subtype.val hh⟩

namespace Wave

variable [DistribMulAction GA M] [SMulCommClass GA ℤ_[p] M]

variable {q : Primes} {U : Subgroup (Kq q)} {L : Level} {x : Tide p M}

lemma stable : Stable q U x ↔ ∀ z, Stable q U (x z) :=
  ⟨fun h z k hk => DFunLike.congr_fun (h k hk) z,
    fun h k hk => ext fun z => h z k hk⟩

lemma sph : Sph q x ↔ ∀ z, Sph q (x z) := stable

lemma fixed : Fixed L x ↔ ∀ z, Fixed L (x z) :=
  ⟨fun h z q => stable.mp (h q) z, fun h q => stable.mpr fun z => h z q⟩

lemma centered : Centered x ↔ ∀ z, Centered (x z) :=
  ⟨fun h z g hg => DFunLike.congr_fun (h g hg) z,
    fun h g hg => ext fun z => h z g hg⟩

@[simp] lemma act_batch (b : Batch q) (x : Tide p M) (z) :
    b.act x z = b.act (x z) :=
  b.map (read z) (fun _ _ => rfl) _

@[simp] lemma hec_apply (q : Primes) (x : Tide p M) (z) : Hec q x z = Hec q (x z) :=
  act_batch _ _ _

@[simp] lemma up_apply (q : Primes) (x : Tide p M) (z) : Up q x z = Up q (x z) :=
  act_batch _ _ _

@[simp] lemma lower_apply (q : Primes) (n : ℕ) (x : Tide p M) (z) :
    Lower q n x z = Lower q n (x z) :=
  act_batch _ _ _

lemma new {n : ℕ} : New q n x ↔ ∀ z, New q n (x z) :=
  ⟨fun h z => h.map (read z) (fun _ _ => rfl), fun h =>
    ⟨stable.mpr (fun z => (h z).stable),
      ext fun z => by simpa using (h z).left,
      ext fun z => by simpa using (h z).right⟩⟩
