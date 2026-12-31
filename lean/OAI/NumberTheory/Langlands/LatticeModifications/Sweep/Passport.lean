module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.GateStock.TowGate
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Taut
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Drift.Slip

/-!
# Kinematics through stamp crossings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Filter Topology GateStock

variable {X Y X' : Dial} {a c ξ r : ℝ} {B : Bulletin}

def Park (X X' : Dial) (φ : X.C ⟶ X'.C)
    (home : ℚ → Set X.C.Obj) (house : ℚ → Set X'.C.Obj) : Prop :=
  ∀ s, ∀ v ∈ home s, ∃ w ∈ house s, Nonempty (φ.obj v ≅ w)

lemma Bulletin.Quote.cross
    {F G : X.C.Obj ⥤ X.C.Obj} {F' G' : X'.C.Obj ⥤ X'.C.Obj}
    {α : F ⟶ G} {β : F' ⟶ G'}
    {home : ℚ → Set X.C.Obj} {house : ℚ → Set X'.C.Obj}
    {φ : X.C ⟶ X'.C}
    (d : X.Shows X' φ 1) (p : Park X X' φ home house)
    (eq : ∀ v z t, miss (X.price z) t (α.app v) =
      miss (X'.price z) t (β.app (φ.obj v)))
    (q : B.Quote house β a c ξ r) :
    B.Quote home α a c ξ r := by
  intro s z b k η ε e a' c' x'
  apply (q s z b k η ε e a' c' x').pull d (p s)
  simp [task,eq]


variable {ι : Type} {U : UFrame ι} [U.CI] {D E : ι → Dial}

/-- Entry into a priced sample. -/
structure Passport (U : UFrame ι) (X : Dial) (D : ι → Dial) where
  K : BUP U (fun i => (D i).C)
  fare : ∀ z, K.MatchesNow (fun i => (D i).price z)
  φ : X.C ⟶ K.cat
  shows : X.Shows (aggregate fare) φ 1

namespace Passport

variable (P : Passport U X D)

def Rep (v : X.C.Obj) (w : ∀ i, (D i).C.Obj) : Prop :=
  ∃ (_ : P.K.Bulk w), Nonempty (P.φ.obj v ≅ P.K.ob ⟨w,‹_›⟩)

def Parks (home : ℚ → Set X.C.Obj) (house : ∀ i, ℚ → Set (D i).C.Obj) : Prop :=
  ∀ s, ∀ v ∈ home s, ∃ w, P.Rep v w ∧
    ∀ᶠ i in U.f, ∃ u ∈ house i s, Nonempty (w i ≅ u)

variable [BUP.Law]

lemma floe {v w} (h : P.Rep v w) : Floe U X D v w := by
  obtain ⟨k,⟨j⟩⟩ := h
  have t : Track X (aggregate P.fare) v (P.K.ob ⟨w,k⟩) :=
    (Track.of_shows P.shows v).trans (.iso j)
  exact Floe.turn (fun z => (P.fare z).stamp ⟨w,k⟩) t.symm
    (Eventually.of_forall fun _ => .refl)

lemma rep (v) : ∃ w, P.Rep v w := by
  obtain ⟨x,⟨j⟩⟩ := (P.fare I).valid.exists_rep (P.φ.obj v)
  exact ⟨_,x.2,⟨j.symm⟩⟩

variable {f : X.C.Obj → Y.C.Obj} {g : ∀ i, (D i).C.Obj ⥤ (E i).C.Obj}
  {t : ι → ℝ}

lemma clutch {m : Meter}
    (hr : 0 < r) (tc : Tendsto t U.f (𝓝 r))
    (exact : ∀ᶠ i in U.f, @TriCat.Exact (D i).C.triCat (E i).C.triCat (g i))
    (k : ∀ᶠ i in U.f, m.Clutches (D i) (E i) (g i).obj a c (t i))
    (h : ∀ ⦃v w⦄, P.Rep v w →
      Floe U Y E (f v) (fun i => (g i).obj (w i))) :
    m.Clutches X Y f a c r := by
  intro z δ s v
  obtain ⟨_,b⟩ := P.rep v
  exact Drift.of_stamp hr tc (P.floe b z) (h b z) exact
    (k.mono fun _ n => n z δ s)

lemma quote
    {F G : X.C.Obj ⥤ X.C.Obj}
    {F' G' : ∀ i, (D i).C.Obj ⥤ (D i).C.Obj}
    {α : F ⟶ G} {β : ∀ i, F' i ⟶ G' i}
    {home : ℚ → Set X.C.Obj}
    {house : ∀ i, ℚ → Set (D i).C.Obj}
    (tc : Tendsto t U.f (𝓝 r))
    (p : P.Parks home house)

    (eq : ∀ ⦃v w⦄, P.Rep v w → ∀ z l,
      Tendsto (fun i => miss ((D i).price z) l ((β i).app (w i))) U.f
        (𝓝 (miss (X.price z) l (α.app v))))
    (q : ∀ᶠ i in U.f, B.Quote (house i) (β i) a c ξ (t i)) :
    B.Quote home α a c ξ r := by
  intro s z b k η ε e a' c' x'
  refine sample P.fare P.shows (R := fun i => task (house i s) (β i) (t i))
    ?_ ?_ (q.mono fun _ q => q s z b k η ε e a' c' x')
  · intro v hv
    obtain ⟨w,⟨hw,j⟩,l⟩ := p s v hv
    exact ⟨⟨w,hw⟩,j,l⟩
  · intro y v l
    obtain ⟨w,hw,j⟩ := P.rep v
    rw [one_mul]
    exact ⟨⟨w,hw⟩,j,tc.mul (eq ⟨hw,j⟩ y l)⟩

end Passport
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
