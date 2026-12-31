module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge.Clear
public import OAI.NumberTheory.Langlands.BUP.UltraHom
public import OAI.NumberTheory.Langlands.TriCat.TriShift
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.Cuts.IntegralEuler
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Raw calculations in fog

Aviation: lifting families of objects and arrows. The raw type here
is an abbreviation for the pre-quotient object type.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge

open DG CategoryTheory Limits Filter

variable {I : Type} (g : Gauge I) {C : I → DGCat.{0}} [∀ i, Stable (C i)] (P : BUP.Prices C)

abbrev Air := (g.fog P).pre.Obj

namespace Air

variable {g P}

abbrev z (X : g.Air P) : g.world P := (g.fog P).ob X

def map (X Y : g.Air P) (f : ∀ i, X.1 i ⟶ Y.1 i) : X.z ⟶ Y.z :=
  (g.fog P).q.h.map ((g.fog P).hom (X := X) (Y := Y) f)

variable (X Y Z : g.Air P)

lemma map_id : X.map X (fun _ => 𝟙 _) = 𝟙 X.z := by
  refine (congrArg ((g.fog P).q.h.map) ((g.fog P).pre_hom_ext ?_)).trans
    ((g.fog P).q.h.map_id X)
  intro i
  rw [BUP.eval_hom, CategoryTheory.Functor.map_id]; rfl

lemma map_comp (f : ∀ i, X.1 i ⟶ Y.1 i) (r : ∀ i, Y.1 i ⟶ Z.1 i) :
    X.map Z (fun i => f i ≫ r i) = X.map Y f ≫ Y.map Z r := by
  rw [map,map,map,← CategoryTheory.Functor.map_comp]
  apply congrArg
  exact (g.fog P).pre_hom_ext fun i => by simp; rfl

lemma map_zero : X.map Y (fun _ => 0) = 0 := by
  refine (congrArg ((g.fog P).q.h.map) ((g.fog P).pre_hom_ext ?_)).trans
    ((g.fog P).q.h.map_zero X Y)
  intro i
  rw [BUP.eval_hom, CategoryTheory.Functor.map_zero]; rfl

lemma map_add (f r : ∀ i, X.1 i ⟶ Y.1 i) : X.map Y (fun i => f i + r i) =
    X.map Y f + X.map Y r := by
  rw [map,map,map,← CategoryTheory.Functor.map_add]
  apply congrArg
  exact (g.fog P).pre_hom_ext fun i => by rw [CategoryTheory.Functor.map_add,
    BUP.eval_hom,BUP.eval_hom,BUP.eval_hom]; rfl

variable [BUP.Law]

lemma mass : g.mass P X.z = g.bar (fun i => (P i).mass (X.1 i)) :=
  (g.clear P).mass X (Iso.refl _)

lemma value {χ M} (h : Bound P χ M) : g.value P χ X.z = g.bar (fun i => χ i (X.1 i)) :=
  (g.clear P).reads h X (Iso.refl _)

lemma isZero : IsZero X.z ↔ g.bar (fun i => (P i).mass (X.1 i)) = 0 := by
  rw [(g.clear P).isZero,X.mass]

variable (g P) in
lemma good : (g.fog P).EventuallyExact (D := g.world P) (g.fog P).q.h :=
  haveI := (g.clear P).valid.pre_stable
  ⟨inferInstance,(g.fog P).q.exact,fun X h => (Air.isZero X).mpr
    ((g.congr (h.mono fun i t => (P i).mass_of_isZero t)).trans g.bar_zero)⟩

lemma iso (h : ∀ᶠ i in g.f, Nonempty (X.1 i ≅ Y.1 i)) : Nonempty (X.z ≅ Y.z) :=
  (good g P).obj_iso h

lemma map_congr {f r : ∀ i, X.1 i ⟶ Y.1 i} (h : ∀ᶠ i in g.f, f i = r i) :
    X.map Y f = X.map Y r :=
  (good g P).map_eq (by simpa)

lemma map_iso (f : ∀ i, X.1 i ⟶ Y.1 i) (h : ∀ᶠ i in g.f, IsIso (f i)) :
    IsIso (X.map Y f) :=
  (good g P).map_isIso (by simpa)

lemma tri (f : ∀ i, X.1 i ⟶ Y.1 i) (r : ∀ i, Y.1 i ⟶ Z.1 i)
    (h : ∀ᶠ i in g.f, (C i).triCat.tri (f i) (r i)) :
    (g.world P).tri (X.map Y f) (Y.map Z r) :=
  (good g P).map_tri (by simpa)

lemma ext (h : ∀ᶠ i in g.f, (C i).triCat.ext (X.1 i) (Y.1 i) (Z.1 i)) :
    (g.world P).ext X.z Y.z Z.z := (good g P).obj_ext h

lemma susp (h : ∀ i, (C i).triCat.susp (X.1 i) (Y.1 i)) :
    (g.world P).susp X.z Y.z := by
  have := (g.clear P).valid.pre_stable
  obtain ⟨Z,s⟩ := (g.fog P).pre.triCat.exists_susp X
  have u := Air.iso Z Y (.of_forall fun i => (s.map ((g.fog P).eval i).exact).iso (h i))
  exact (s.map (g.fog P).q.exact).of_iso (.refl _) u.some


end Air

abbrev Band (X : ∀ i, (C i).triCat) := (g.fog P).Bulk X

variable {g P}

namespace Band

variable {X Y Z : ∀ i, (C i).triCat}

lemma ext (x : Band g P X) (z : Band g P Z) (h : ∀ i, (C i).triCat.ext (X i) (Y i) (Z i)) :
    Band g P Y := by
  obtain ⟨a,b,x⟩ := x
  obtain ⟨c,d,z⟩ := z
  exact ⟨min a c, max b d, (x.and z).mono fun i ⟨u,v⟩ =>
    ⟨(P i).high_ext (h i) ((P i).high_mono u.1 (min_le_left ..)) ((P i).high_mono v.1 (min_le_right ..)),
      (P i).low_ext (h i) ((P i).low_mono u.2 (le_max_left ..)) ((P i).low_mono v.2 (le_max_right ..))⟩⟩

lemma shift (x : Band g P X) (j : ℤ) : Band g P (fun i => (C i).triCat.shift (X i) j) := by
  obtain ⟨a,b,x⟩ := x
  exact ⟨a+j,b+j,x.mono fun i u => ⟨((P i).high_shift_int j).mpr u.1, ((P i).low_shift_int j).mpr u.2⟩⟩

lemma right (x : Band g P X) (y : Band g P Y) (h : ∀ i, (C i).triCat.ext (X i) (Y i) (Z i)) :
    Band g P Z :=
  y.ext (x.shift 1) fun i => (h i).rot ((C i).triCat.shift_one _)

lemma cut {p} (y : Band g P Y) (h : ∀ i, (P i).IsCut p (X i) (Y i) (Z i)) :
    Band g P X ∧ Band g P Z := by
  obtain ⟨a,b,y⟩ := y
  exact ⟨⟨a,b,y.mono fun i u => ⟨((h i).high_of_high u.1).1,(h i).low_A u.2⟩⟩,
    a,b,y.mono fun i u => ⟨(h i).high_B u.1, ((h i).low_of_low u.2).2⟩⟩

end Band

namespace Air

variable (X : g.Air P)

lemma band : Band g P X.1 := X.2

def upper (p : ℝ) : g.Air P := ⟨_,(X.band.cut fun i => (P i).cut p _).1⟩

def lower (p : ℝ) : g.Air P := ⟨_,(X.band.cut fun i => (P i).cut p _).2⟩

def shift (j : ℤ) : g.Air P := ⟨_,X.band.shift j⟩

variable [BUP.Law]

lemma cut (p) : (g.world P).ext (X.upper p).z X.z (X.lower p).z :=
  Air.ext _ _ _ (.of_forall fun i => ((P i).cut p _).ext)

lemma shift_iso (j : ℤ) : Nonempty ((X.shift j).z ≅ (g.world P).shift X.z j) := by
  have := (g.clear P).valid.pre_stable
  obtain ⟨u⟩ := (g.fog P).q.exact.shift X j
  obtain ⟨i⟩ := Air.iso ((g.fog P).pre.triCat.shift X j) (X.shift j)
    (.of_forall fun i => ((g.fog P).eval i).exact.shift X j)
  exact ⟨i.symm ≪≫ u⟩

lemma map_iso_iff (Y : g.Air P) (f : ∀ i, X.1 i ⟶ Y.1 i) :
    IsIso (X.map Y f) ↔ g.bar (fun i => (P i).cost (f i)) = 0 := by
  choose z r t using fun i => (C i).triCat.cone (f i)
  let Z : g.Air P := ⟨z,X.band.right Y.band fun i => (t i).ext⟩
  rw [(X.tri Y Z f r (.of_forall t)).iso₁_iff, Z.isZero, funext fun i => (P i).cost_eq (t i)]

end Air
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge
