module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Paint
import OAI.NumberTheory.Langlands.AG.WK.Mask
import OAI.NumberTheory.Langlands.AG.WK.KoszEqual

/-! # Forcing weak K calculations inside a clopen -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
open _root_.CategoryTheory AG Space

variable (k : Type) [Field k]

class EmptyK : Prop where
  vanish (X : Node k) : X.cap = ∅ → ∀ x : X.K, x = 0

variable {k} {X : Node k} {U : Set X.space.Pt}

/-- Presenting the behaviour inside a clopen by pullbacks -/
structure Inside (X : Node k) (U : Set X.space.Pt) where
  Y : Space k
  gd : GD Y
  f : Y ⟶ X.space
  map : GD.Map gd X.gd f
  cap : Set Y.Pt
  sub : ptMap f ⁻¹' X.cap ⊆ cap
  mem : ∀ p, ptMap f p ∈ U

abbrev Inside.pull (r : Inside X U) := WK.pullG r.map r.sub

def Map.inside {Y : Node k} (u : Y.Map X) (h : ∀ p, ptMap u.f p ∈ U) : Inside X U :=
  ⟨_,_,_,u.map,_,u.sub,h⟩

def inside {T} (t : EO.Profile X.gd T) (i : t.Cut U Set.univ)
    {s} (e : t.Cut X.cap s) : Inside X U :=
  ⟨_,_,_,t.map,_,e.symm.subset,fun p => i.subset (show p ∈ _ from trivial)⟩


def Dark (X : Node k) (U : Set X.space.Pt) (x : X.K) :=
  ∀ r : Inside X Uᶜ, r.pull x = 0


variable {V : Set X.space.Pt}

lemma Inside.fits (r : Inside X U) (h : U ∩ V ⊆ X.cap) :
    ptMap r.f ⁻¹' V ⊆ r.cap :=
  fun _ p => r.sub (h ⟨r.mem _,p⟩)

lemma mask [EmptyK k] (s : X.gd.Stable U) (c : IsClopen U)
    (h : U ∩ V ⊆ X.cap) (x : WK V X.gd.steps) :
    ∃ y, X.Dark U y ∧ ∀ r : Inside X U, r.pull y = WK.pullG r.map (r.fits h) x := by
  obtain ⟨m,g⟩ := WK.exists_mask s c
  refine ⟨WK.mul h m x,?_,?_⟩
  · intro r
    have e : ptMap r.f ⁻¹' U ⊆ (∅ : Set r.Y.Pt) :=
      fun p i => (r.mem p i).elim
    have a : WK.pullG r.map e m = 0 :=
      EmptyK.vanish ⟨r.Y,r.gd,∅,isClosed_empty,r.gd.stable_empty⟩ rfl _
    rw [Inside.pull,WK.pullG_mul _ e (Set.subset_univ _) _ (by simp),a,map_zero]
    rfl
  · intro r
    rw [Inside.pull,WK.pullG_mul _ (Set.subset_univ _) (r.fits h) _ Set.inter_subset_right,
      g _ r.mem,WK.one_mul]

lemma Dark.ewk [WK.StackAPI k] {x} (h : X.Dark U x)
    {T} (t : EO.Profile X.gd T) (i : t.Cut Uᶜ Set.univ) {s} (e : t.Cut X.cap s) :
    t.ewk e x = 0 :=
  t.ewk_of_pull _ _ _ (by rw [map_zero]; exact (h (inside t i e)).symm)


lemma mask_inside [EmptyK k] [WK.StackAPI k]
    (s : X.gd.Stable U) (c : IsClopen U) (x : X.K) :
    ∃ y, X.Dark U y ∧ (∀ r : Inside X U, r.pull y = r.pull x) ∧
      ∀ {T} (t : EO.Profile X.gd T), t.Cut U Set.univ →
        ∀ {S} (e : t.Cut X.cap S), t.ewk e y = t.ewk e x := by
  obtain ⟨y,d,p⟩ := mask s c Set.inter_subset_right x
  exact ⟨_,d,p,fun t i _ e =>
    t.ewk_of_pull _ _ _ (by rw [t.pull_ewk];exact (p (inside t i e)).symm)⟩

lemma Inside.full (r : Inside X U) (h : U ⊆ X.cap) :
    Set.univ ⊆ r.cap := fun _ _ => r.sub (h (r.mem _))

lemma Inside.slice (r : Inside X U) {d : EStamp X.gd} (h : U ∩ d.supp ⊆ X.cap) :
    (d.pull r.map).supp ⊆ r.cap := by
  rw [EStamp.pull_supp]
  exact r.fits h


variable [EmptyK k] [WK.StackAPI k]

lemma mask_unit (s : X.gd.Stable U) (c : IsClopen U) (h : U ⊆ X.cap) :
    ∃ y, X.Dark U y ∧
      (∀ r : Inside X U, r.pull y = WK.enlarge (r.full h) 1) ∧
      ∀ {T} (t : EO.Profile X.gd T), t.Cut U Set.univ →
        ∀ e : t.Cut X.cap Set.univ, t.ewk e y = 1 := by
  obtain ⟨y,d,p⟩ := mask s c (V:=Set.univ) (by simpa) 1
  refine ⟨_,d,fun r => ?_,fun t i e => t.ewk_of_pull _ _ _ ?_⟩
  · rw [p,WK.one_eq,WK.pullG_of,WK.one_eq,WK.enlarge_of]
    rfl
  · refine (WK.pullG_one _).trans ?_
    exact ((p (inside t i e)).trans (WK.pullG_one _)).symm

lemma mask_slice (s : X.gd.Stable U) (c : IsClopen U)
    {d : EStamp X.gd} (h : U ∩ d.supp ⊆ X.cap) :
    ∃ y, X.Dark U y ∧
      (∀ r : Inside X U, r.pull y = WK.koszE _ (r.slice h)) ∧
      ∀ {T} (t : EO.Profile X.gd T), t.Cut U Set.univ →
        ∀ {S} (e : t.Cut X.cap S) {b}, t.Sees d b →
          ∃ g, t.ewk e y = WK.koszE b g := by
  obtain ⟨y,j,p⟩ := mask s c h (WK.koszE d subset_rfl)
  have f (r : Inside X U) := (p r).trans (WK.pull_koszE ..)
  refine ⟨_,j,f,?_⟩

  intro T t i S e b v
  have g := (i.inter v.cut).mono e h
  rw [Set.univ_inter] at g
  refine ⟨g,t.ewk_of_pull _ _ _ ?_⟩
  rw [WK.pull_koszE]
  exact (WK.koszE_same v _ _).trans (f (inside t i e)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
