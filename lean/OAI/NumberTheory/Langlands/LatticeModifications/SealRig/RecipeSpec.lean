module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.TileDisk
public import OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Disk
public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Lift
public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Complete

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealRig

open CategoryTheory Limits DG

section Bijective

open SealCell

variable {B : SealBase} {s : Seal B} {m : Seal.Mode}
  {D E : DGCat.{0}}
  [Stable D] {F G : Enh s.S D}

variable (h : Stock s m)
    (a : s.Echo m F) (b : s.Echo m G) (o : s.Orth F G)

include h a b o

lemma disks {n} (hn : n ≤ 0) : Disk (s.gen.pre D) F G n := by
  apply Site.Built.disk_lift h.built F G
  · intro K L k hk u
    exact disk_triv (Free.triv hk D) _ _
  · intro t u w
    obtain ⟨x,rfl⟩ := all_run u
    exact tile_disk h.complete a b o hn t x (h.allow t x w)

theorem Stock.all_bijective {n} (hn : n ≤ 0) :
    Function.Bijective ((@(s.gen.pre D).map F G).homology n) := by
  refine ⟨?_,Chain.DiskLift.surj_h (disks h a b o hn)⟩
  rw [← sub_add_cancel n 1]
  exact Chain.DiskLift.inj_h (disks h a b o (by omega))

theorem Stock.bijective :
    Function.Bijective (fun u : F ⟶ G => (s.restrict D).map u) :=
  h.all_bijective a b o (n := 0) le_rfl

end Bijective

section RecipeSpec

variable [StrictifyLaw] {B : SealBase} {m : Seal.Mode} (c : ∀ i, m.Complete (B.price i))

include c

section
variable (s : Seal B) (r : Recipe B m s.gen s.test)
  (d : ∀ i, (s.price i).Display (B.price i) s.test.h)

include r d

lemma recipe_stock : Stock s m :=
  have b := fun i => r.furnish.complete i (d i) (c i)
  ⟨b,r.built,allow_reflect d b c⟩

theorem recipe_spec : s.Spec m := by
  have h := recipe_stock c s r d
  exact {
    agreement := ⟨eqToIso r.eqn⟩
    conservative := r.furnish.conservative
    display := d
    complete := h.complete
    lift := h.lift
    bijective := h.bijective
  }

end

theorem solved {S : DGCat.{0}} [Stable S] {x : Diag B.K S} {p : Enh S B.T}
    (r : Recipe B m x p) :
    ∃ Q, Seal.Spec ({ S := S, gen := x, test := p, price := Q } : Seal B) m := by
  obtain ⟨Q,d⟩ := r.furnish.prices
  exact ⟨Q,recipe_spec c _ r d⟩

theorem literal_exists [MoritaLaw] :
    ∃ s : Seal B, s.Spec m ∧ Nonempty (Recipe B m s.gen s.test) := by
  obtain ⟨_,_,_,_,⟨r⟩⟩ := make B m
  obtain ⟨_,h⟩ := solved c r
  exact ⟨_,h,⟨r⟩⟩

end RecipeSpec

end OAI.NumberTheory.Langlands.LatticeModifications.SealRig
