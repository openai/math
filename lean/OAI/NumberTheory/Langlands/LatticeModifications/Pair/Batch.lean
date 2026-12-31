module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.House
public import OAI.NumberTheory.Langlands.AbelBipro

/-!
# Adding batches to a hall

A hall obtained by freely adjoining finite sums of atoms.
This supplies checkerboard observations like a box (or several
copies of a box), still using the plain-atom contact kernels.

This file has the constructor and its definitional computation data.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

universe u

variable {I : Type} [Finite I]

section
variable {C D : Ac}

@[instance_reducible] def afSum (f : I → AF C D) : AF C D where
  obj z := bipro (fun i => f i z)
  map g := bipro.map (fun i => (f i).map g)
  map_aid z := by simp
  map_seq f₁ f₂ := by simp [bipro.map_seq_map]
  map_add f₁ f₂ := by simp [bipro.map_add]

def afSum.proj (f : I → AF C D) (i) : AT (afSum f) (f i) where
  app _ := bipro.proj _ i
  natural _ := bipro.map_proj _ i

def afSum.incl (f : I → AF C D) (i) : AT (f i) (afSum f) where
  app z := bipro.incl (fun j => f j z) i
  natural g := (bipro.incl_map (fun j => (f j).map g) i).symm
end

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] {h : House S}

namespace Atom

def weigh (f : I → Atom h) (a : S) :
    IsoA (h.real (bipro (fun i => (f i).wire) ⊗ₒ a)) (bipro (fun i => (f i).view (h.w a))) :=
  (((tRight a).seq h.real).biproIso (fun i => (f i).wire)).trans
    (bipro.iso (fun i => (f i).run a))

theorem weigh_proj (f : I → Atom h) (a : S) (i) :
    (weigh f a).hom ≫ₐ bipro.proj _ i =
      h.real.map (bipro.proj _ i ▷ₐ a) ≫ₐ ((f i).run a).hom := by
  unfold weigh
  change (_ ≫ₐ bipro.map _) ≫ₐ _ = _
  rw [Mor.seq_assoc, bipro.map_proj, AF.biproIso_hom_proj_seq]; rfl

theorem incl_weigh (f : I → Atom h) (a : S) (i) :
    h.real.map (bipro.incl (fun j => (f j).wire) i ▷ₐ a) ≫ₐ (weigh f a).hom =
      ((f i).run a).hom ≫ₐ bipro.incl (fun j => (f j).view (h.w a)) i := by
  unfold weigh
  change ((tRight a).seq h.real).map _ ≫ₐ _ ≫ₐ bipro.map _ = _
  rw [AF.incl_biproIso_hom_seq, bipro.incl_map]

@[instance_reducible] def sum (f : I → Atom h) : Atom h where
  view := afSum (fun i => (f i).view)
  wire := bipro (fun i => (f i).wire)
  compare := {
    app := weigh f
    natural := by
      intro a b g
      change h.real.map (_ ◁ₐ g) ≫ₐ _ = _ ≫ₐ bipro.map _
      refine bipro.ext_in fun i => ?_
      rw [Mor.seq_assoc, weigh_proj, ← Mor.seq_assoc, ← AF.map_seq,
        wl_seq_wr, ← wr_seq_wl, AF.map_seq, Mor.seq_assoc,
        Mor.seq_assoc (weigh f a).hom, bipro.map_proj,
        ← Mor.seq_assoc (weigh f a).hom, weigh_proj, Mor.seq_assoc]
      exact congrArg (_ ≫ₐ ·) ((f i).compare.natural g)
  }

end Atom

/-- Singletons here allow embedding the original observations definitionally. -/
inductive Batch (x : Hall.{u} S) : Type (max u 1)
  | unit (i : x.ix)
  | sum {I : Type} [Finite I] (f : I → x.ix)

namespace Batch

variable {x : Hall S}

@[instance_reducible] def atom : Batch x → Atom x.toHouse
  | .unit i => x.atom i
  | @Batch.sum _ _ _ _ _ _ _ f => Atom.sum (fun i => x.atom (f i))

@[instance_reducible] def Ix : Batch x → Type
  | .unit _ => Unit
  | @Batch.sum _ _ _ _ _ I _ _ => I

instance (b : Batch x) : Finite b.Ix := by cases b <;> unfold Ix <;> infer_instance

@[instance_reducible] def term : (b : Batch x) → b.Ix → x.ix
  | .unit i => fun _ => i
  | @Batch.sum _ _ _ _ _ _ _ f => f

end Batch

@[instance_reducible] def Hall.batch (x : Hall.{u} S) : Hall.{max u 1} S where
  toHouse := x.toHouse
  ix := Batch x
  atom := Batch.atom

/-- A mild hypothesis on triangulated categories, used for positivity
under sums. All our applications have actual shift functors, though the
pricing interface focuses on the triangulated structure. -/
def LinearShift (C : TriCat.{0}) : Prop :=
  ∀ j : ℤ, ∃ F : AF C.ac C.ac, ∀ z,
    Nonempty (IsoA (F z) (C.pack (C.shift (C.unpack z) j)))

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
