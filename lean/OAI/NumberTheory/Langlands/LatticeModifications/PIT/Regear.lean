module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filament
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain

/-!
# Replacing just graded gears
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Supply DG
open scoped Ac

variable {I : Type}

namespace Machine

abbrev Gearing (M : Machine I) := ∀ i, Graded (M.N i) Grade

@[instance_reducible]
def regear (M : Machine I) (r : M.Gearing) : Machine I := { M with R := r }

abbrev Seam (M : Machine I) (r : M.Gearing) := ∀ i, Filament (M.R i) (r i)

namespace Seam
open Filter

variable {M : Machine I} {r : M.Gearing} (f : M.Seam r)

def Works (s : Station I) : Prop :=
  ∀ᶠ i in s.U.f,
    (f i).Law ∧ (f i).Split ∧
    ∀ A ⊆ (s.K i).tokens, A.Plain → ((f i).app (deg A)).IsIso

end Seam
end Machine

variable {M : Machine I} {r : M.Gearing}

/-- Seed policy without guard, still imposing the support regulation. -/
@[instance_reducible]
def Hedge.regear (H : Hedge M) (r : M.Gearing) : Hedge (M.regear r) where
  st := H.st
  roles := H.roles
  region := H.region

namespace Machine.Seam
open Filter

variable (f : M.Seam r)

def shoot {a b} (x : Shoot M a b) : Shoot (M.regear r) a b :=
  fun i => (f i).ent (x.val i)

theorem legal {H : Hedge M} {a b x} (h : H.Legal (a := a) (b := b) x) :
    (H.regear r).Legal (f.shoot x) where
  width := h.width
  supports := h.supports.mono fun i hi =>
    hi.seq ((M.bench i).s.supports_passive _ _)
  accepts := .of_forall fun _ => trivial

def roots (H : Hedge M) :
    H.grove.graph.Map (H.regear r).grove.graph where
  obj x := ⟨x.val, ⟨x.property.usage, x.property.width, x.property.bound⟩⟩
  map e := ⟨f.shoot e.shoot, f.legal e.legal⟩

def seeds (H : Hedge M) {D : Type} [AddCommGroup D] (eff : D → Prop) :
    (H.grove.seeds eff).Map ((H.regear r).grove.seeds eff) :=
  (f.roots H).box (.id _)

/-- Annual change-of-gear on the matrix. -/
def Sews (U : UFrame I) {p q} (x : MX M p q) (y : MX (M.regear r) p q) : Prop :=
  ∀ᶠ i in U.f, ∀ j, y.val i j = (f i).mat (x.val i j)

namespace Works

variable {f} {s : Station I} (h : f.Works s)
include h

theorem wl {p q} {x : MX M p q} {y} (t : f.Sews s.U x y) (w) :
    f.Sews s.U (x.wl w) (y.wl (M := M.regear r) w) := by
  filter_upwards [h,t] with i hi ti j
  exact (congrArg (Mat.wl _) (ti j)).trans (hi.1.mat_wl _ _).symm

theorem wr {p q} {x : MX M p q} {y} (t : f.Sews s.U x y) (w) :
    f.Sews s.U (x.wr w) (y.wr w) := by
  filter_upwards [h,t] with i hi ti j
  exact (congrArg (Mat.wr · _) (ti j)).trans (hi.1.mat_wr _ _).symm

theorem seeds_mx (H : Hedge M) {D : Type} [AddCommGroup D] (eff : D → Prop)
    {x y} (e : (H.grove.seeds eff).edge x y) :
    f.Sews s.U (H.grove.mx eff e) (without_expected_type (H.regear r).grove.mx eff ((f.seeds H eff).map e)) := by
  filter_upwards [h] with i hi j
  cases e
  · rfl
  · exact Mat.ext fun _ _ => (hi.1.ent_id ..).symm

end Works
end Machine.Seam
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
