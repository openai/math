module

public import OAI.NumberTheory.Langlands.LatticeModifications.MassSpace
import OAI.NumberTheory.Langlands.AG.ZarCover
import OAI.NumberTheory.Langlands.RelativeLocal
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
public import OAI.NumberTheory.Langlands.PerfectionPullback
public import OAI.NumberTheory.Langlands.AG.Separated

/-!
# Truncated bounded lattice space
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space _root_.CategoryTheory

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n d : ℕ} {X Y : Space k} {A : CommAlgCat.{0} k}

lemma lat_le_perfect {f g : X ⟶ lat p k n} [PerfectLocal p X]
    (h : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A), f.app x ≤ g.app x)
    (x : X A) : f.app x ≤ g.app x := by
  apply lat.le_local
  refine ((PerfectLocal.zarEquiv (p := p)).surj x).mono ?_
  rintro B φ ⟨y,hy⟩
  rw [← f.naturality, ← g.naturality, ← hy]
  change f.app (X.map (core.proj p B) y) ≤ g.app (X.map (core.proj p B) y)
  erw [f.naturality,g.naturality]
  exact lat.map_le _ (h _)

private lemma zar [Zariski X] (f g : X ⟶ lat p k n) : Zariski (lat.le f g).space := by
  apply Subsp.Saturated.zariski
  intro A x hx
  change f.app x ≤ g.app x
  refine lat.le_local (ZLocal.mono hx fun φ h => ?_)
  rw [← f.naturality, ← g.naturality]
  exact h

variable (p k n)

abbrev upper (X : Space k) := X.toPt ≫ lat.stdHom p k n
abbrev lower (a : ℕ) (X : Space k) := upper p k n X ≫ lat.shrink p k n a

abbrev top := lat.le (𝟙 _) (upper p k n _)
abbrev casework (a : ℕ) := lat.le (lower p k n a _) (top p k n).ι

def Crate (a : ℕ) := (casework p k n a).space

namespace Crate
variable (a : ℕ)

instance : PerfectLocal p (Crate p k n a) := by unfold Crate; infer_instance

instance : Zariski (Crate p k n a) := by
  have : Zariski (top p k n).space := zar _ _
  exact zar _ _

def ι : Crate p k n a ⟶ lat p k n := (casework p k n a).ι ≫ (top p k n).ι
instance : Mono (ι p k n a) := by unfold ι Crate; infer_instance

variable {p k n a}

lemma below (x : Crate p k n a A) : (ι p k n a).app x ≤ lat.std .. := x.val.property
lemma above (x : Crate p k n a A) : shrinkBy (a:ℤ) (lat.std ..) ≤ (ι p k n a).app x := x.property

lemma near (x : Crate p k n a A) : Commens ((ι p k n a).app x) (lat.std ..) :=
  ⟨a,(Within.refl a _).forward.trans (below x),above x⟩

lemma lift (f : X ⟶ lat p k n)
    (lo : ∀ {A} (x : X A), f.app x ≤ lat.std ..)
    (hi : ∀ {A} (x : X A), shrinkBy (a:ℤ) (lat.std ..) ≤ f.app x) :
    ∃ g, g ≫ ι p k n a = f :=
  ⟨(casework p k n a).lift ((top p k n).lift f lo) hi,rfl⟩
end Crate
variable {p k n}

lemma closed_swap {Z : Space k} {f : X ⟶ Z} {g : Y ⟶ Z} [Mono f]
    (h : ClosedImm g) (a : ∃ i, i ≫ g = f) (b : ∃ j, j ≫ f = g) :
    ClosedImm f := by
  have := h.mono
  obtain ⟨i,a⟩ := a
  obtain ⟨j,b⟩ := b
  have : IsIso i := ⟨j,by simp [← cancel_mono f,a,b],by simp [← cancel_mono g,a,b]⟩
  rw [← a]
  exact (ClosedImm.of_isIso i).comp h

lemma Crate.sep (a : ℕ) : Separated (Crate p k n a).toPt := by
  let f := (Crate p k n a).toPt
  have : PerfectLocal p (pb f f) := PerfectLocal.of_iso p
    ((prod.isPullback ..).isoIsPullback _ _ (pb.isPullback f f))
  have : Mono (diagonal f ≫ pb.fst f f) := inferInstanceAs (Mono (𝟙 (Crate p k n a)))
  have := mono_of_mono (diagonal f) (pb.fst f f)
  let i := ι p k n a
  let l := pb.fst f f ≫ i
  let r := pb.snd f f ≫ i
  let s := lat.le l r
  let t := lat.le (s.ι ≫ r) (s.ι ≫ l)
  have h : lat.Close l r := fun _ _ x =>
    (near ((pb.fst f f).app x)).trans (near ((pb.snd f f).app x)).symm
  have h' : ClosedImm t.ι := lat.Close.closedImm (fun _ _ x => (h (s.ι.app x)).symm)
  constructor
  apply closed_swap (h'.comp h.closedImm)
  · exact ⟨t.lift (s.lift (diagonal f) (fun _ => le_rfl)) (fun _ => le_rfl),rfl⟩
  · refine ⟨(t.ι ≫ s.ι) ≫ pb.fst f f,pb.hom_ext rfl ?_⟩
    rw [← cancel_mono i]
    exact hom_ext (fun _ x => le_antisymm x.val.property x.property)

variable {a : ℕ}

structure Window (a : ℕ) (f : X ⟶ lat p k n) : Prop where
  below {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
    lat.lattice (f.app x) ≤ Lat.std ..
  above {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
    shrinkBy (a:ℤ) (Lat.std ..) ≤ lat.lattice (f.app x)

lemma Crate.window : Window a (ι p k n a) where
  below x := Lat.pt_le.mp (by rw [Lat.pt_std,lat.pt_lattice]; exact below x)
  above x := Lat.pt_le.mp (by
    rw [Lat.shrinkHom_pt.shrink,Lat.pt_std,lat.pt_lattice]
    exact above x)

lemma Window.lift {f : X ⟶ lat p k n} [PerfectLocal p X] (h : Window a f) :
    ∃ g, g ≫ Crate.ι p k n a = f := by
  apply Crate.lift
  · refine fun {_} => lat_le_perfect (g := upper p k n X) (fun x => ?_)
    simpa only [lat.pt_lattice,Lat.pt_std] using! Lat.pt_le.mpr (h.below x)
  · refine fun {_} => lat_le_perfect (f := lower p k n a X) (fun x => ?_)
    simpa only [lat.pt_lattice,Lat.shrinkHom_pt.shrink,Lat.pt_std] using!
      Lat.pt_le.mpr (h.above x)

lemma Window.comp {f : X ⟶ lat p k n} (h : Window a f) (g : Y ⟶ X) :
    Window a (g ≫ f) :=
  ⟨fun x => h.below (g.app x),fun x => h.above (g.app x)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
