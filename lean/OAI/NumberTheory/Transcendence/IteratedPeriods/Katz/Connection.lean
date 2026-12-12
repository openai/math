module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.HorizontalFrames

/-!
# Katz calibration

We describe the connection for an algebraic family by filtering absolute forms
by base degree and taking the quotient by the second filtration step.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Katz

open CategoryTheory AlgebraicGeometry LogFam LogSch

variable {ι J : Type} [SmallCategory J] {S : Sites.{0} J}

/-- A map of coefficients at the graded level (without commuting with d). -/
structure Graded (A B : Coeffs.{0,0} S) where
  f (j : J) (p : (S.obj j).pt) (n : ℤ) :
    ((A.obj j).stalk p).E n →+ ((B.obj j).stalk p).E n
  map (j n) : ((A.obj j).sheets n).Map ((B.obj j).sheets n) (fun p => f j p n)
  commute {i j} (e : i ⟶ j) (p n x) :
    (B.atPt e p).f n (f j (S.map e p) n x) = f i p n ((A.atPt e p).f n x)

structure Roof (ι : Type) (A B : Coeffs.{0,0} S) where
  K : Coeffs.{0,0} S
  p : K.Hom B
  q (i : ι) : K.Hom B
  /-- Absolute summand (kills base filtration step 2). -/
  ab : A.Hom K
  /-- Relative summands (one per coordinate). -/
  rel (i : ι) : Graded B K

variable [Fintype ι]

/-- Certificate at one stalk for the shifted exact sequence
`B[-1]^ι → A/Fil² → B`, cone and its maps.

`w` = wedge on left with pulled-back differential.
-/
structure SplitExtension {A B K : Cx.{0}} (π : A ⟶ₖ B)
    (w : (i : ι) → {n m : ℤ} → n+1=m → (A.E n →+ A.E m))
    (p : K ⟶ₖ B) (q : ι → (K ⟶ₖ B))
    (ab : A ⟶ₖ K) (r : ι → (n : ℤ) → B.E n →+ K.E n) : Prop where
  surj n : Function.Surjective (π.f n)
  first {n m} (e : n+1=m) x : π.f m x = 0 ↔ ∃ y : ι → A.E n, ∑ i, w i e (y i) = x
  second {n m} (e : n+1=m) (y : ι → A.E n) :
    ab.f m (∑ i, w i e (y i)) = 0 ↔ ∀ i, π.f n (y i) = 0
  -- Thus ab embeds A/Fil² as soon as we check p ab = π.
  p_ab (n x) : p.f n (ab.f n x) = π.f n x
  q_ab (i n x) : (q i).f n (ab.f n x) = 0
  p_rel (i n y) : p.f n (r i n y) = 0
  q_rel [DecidableEq ι] (i j n y) : (q j).f n (r i n y) = if j = i then y else 0
  horizontal (n x) : (∀ i, (q i).f n x = 0) → ∃ y, ab.f n y = x
  diff (i) {n m} (e : n+1=m) x :
    K.d e (r i n (π.f n x)) = r i m (B.d e (π.f n x)) - ab.f m (w i e x)

/-! ## Unpacking the cone formula -/

namespace SplitExtension

variable {A B K : Cx.{0}} {π : A ⟶ₖ B}
    {w : (i : ι) → {n m : ℤ} → n+1=m → (A.E n →+ A.E m)}
    {p : K ⟶ₖ B} {q : ι → (K ⟶ₖ B)}
    {ab : A ⟶ₖ K} {r : ι → (n : ℤ) → B.E n →+ K.E n}
    (s : SplitExtension π w p q ab r)
    {n m l : ℤ}
include s

/-- The absolute summand: quotient by two-base-wedge filtration step. -/
lemma quotient (e : n+1=m) (f : m+1=l) x :
    ab.f l x = 0 ↔ ∃ y : ι → ι → A.E n, ∑ i, w i f (∑ j, w j e (y i j)) = x := by
  constructor
  · intro h
    obtain ⟨y,rfl⟩ := (s.first f x).mp (by rw [← s.p_ab,h,map_zero])
    have g := (s.second f y).mp h
    choose z hz using fun i => (s.first e _).mp (g i)
    exact ⟨z, by simp only [hz]⟩
  · rintro ⟨y,rfl⟩
    exact (s.second f _).mpr fun i => (s.first e _).mpr ⟨_,rfl⟩

/-- The relative summands. -/
def lift (r : ι → (n : ℤ) → B.E n →+ K.E n) (y : ι → B.E n) := ∑ i, r i n (y i)

lemma p_lift (y : ι → B.E n) : p.f n (lift r y) = 0 := by
  simp [lift,s.p_rel]

lemma q_lift (y : ι → B.E n) i : (q i).f n (lift r y) = y i := by
  classical
  simp [lift,s.q_rel]

lemma decompose (x : K.E n) :
    ∃ a, ab.f n a + lift r (fun i => (q i).f n x) = x := by
  obtain ⟨a,e⟩ := s.horizontal n (x - lift r (fun i => (q i).f n x)) (fun _ => by
    rw [map_sub,s.q_lift,sub_self])
  exact ⟨a, by rw [e, sub_add_cancel]⟩

/-- Arrow from shifted relative to the absolute summand.
Displayed as an explicit combination of maps. -/
def j (r : ι → (n : ℤ) → B.E n →+ K.E n) (e : n+1=m) (y : ι → B.E n) :=
  lift r (fun i => B.d e (y i)) - K.d e (lift r y)

lemma j_eq (e : n+1=m) (y : ι → A.E n) :
    j r e (fun i => π.f n (y i)) = ab.f m (∑ i, w i e (y i)) := by
  simp [j,lift,s.diff,Finset.sum_sub_distrib]

lemma j_zero (e : n+1=m) (y : ι → B.E n) :
    j r e y = 0 ↔ y = 0 := by
  choose x h using fun i => s.surj _ (y i)
  rw [← funext h,s.j_eq,s.second,funext_iff]
  rfl

lemma exact (e : n+1=m) (x : K.E m) :
    (∃ y, j r e y = x) ↔ p.f m x = 0 ∧ ∀ i, (q i).f m x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    choose z hz using fun i => s.surj _ (y i)
    rw [← funext hz, s.j_eq, s.p_ab]
    exact ⟨(s.first e _).mpr ⟨z,rfl⟩, fun i => s.q_ab i _ _⟩
  · rintro ⟨h,h'⟩
    obtain ⟨z,rfl⟩ := s.horizontal _ _ h'
    rw [s.p_ab] at h
    obtain ⟨y,rfl⟩ := (s.first e _).mp h
    exact ⟨_,s.j_eq e y⟩

omit s in
lemma dj (e : n+1=m) (f : m+1=l) (y : ι → B.E n) :
    K.d f (j r e y) = -(j r f (fun i => B.d e (y i))) := by
  simp [j,Cx.d_d,lift]

omit s in
lemma d_cone (e : n+1=m) (x) (y) :
    K.d e (ab.f n x + lift r y) =
      (ab.f m (A.d e x) - j r e y) + lift r (fun i => B.d e (y i)) := by
  rw [map_add, ab.comm, j]; abel

end SplitExtension

variable (E : Type) [CommRing E]
variable {A : Type} [CommRing A] [Algebra E A]
variable (F : J ⥤ LogFam (units (Sp A))) (t : ι → A)

variable (A) in
abbrev ground := unitsMap (Sp.map (algebraMap E A))

abbrev dx (x : A) : (ground E A).OneForm :=
  (ground E A).family.diff.dx (spScalars _ x)

abbrev Wall (ι) :=
  Roof ι (coeffs (F ⋙ post (ground E A))) (coeffs F)

/-- Simultaneous Katz connecting roof. -/
structure ComputesConnection (L : Wall E F ι) : Prop where
  basis x : ∃ b : Module.Basis ι ((Sp A).Os x)
      (((ground E A).family.diff.stalk x).Omega),
    ∀ i, b i = dx E (t i) x ()
  exactness (j z) : SplitExtension
    (((abs_allows F (ground E A)).map.cxHom.app j).app z)
    (fun i => (((jet F (ground E A) (dx E (t i))).obj j).stalk z).wedge)
    ((L.p.app j).app z)
    (fun i => ((L.q i).app j).app z)
    ((L.ab.app j).app z)
    (fun i => (L.rel i).f j z)
  nonneg (j) : (L.K.obj j).IsGE 0
  qiso : L.p.Qiso
  iso (W : Cell J) (d : ℤ) : Function.Bijective (L.p.hcell W d)

open OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.GenericFiber

def Certified (X : J ⥤ SchFT A) (a : ι → Axis A) : Prop :=
  (∃ L : Wall E (X ⋙ ofSFT _) ι, ComputesConnection E _ t L ∧
    ∀ i (W : Cell J) d x,
      (a i).op W X d ((W.mapN X d).symm (L.p.hcell W d x)) =
        (W.mapN X d).symm ((L.q i).hcell W d x)) ∧
  (∀ (b : Module.Basis ι A Ω[A⁄E]) (_ : ∀ i, b i = KaehlerDifferential.D E A (t i))
    i (W : Cell J) d (s : A) x,
      (a i).op W X d (s • x) =
        s • (a i).op W X d x + b.repr (KaehlerDifferential.D E A s) i • x)

end OAI.NumberTheory.Transcendence.IteratedPeriods.Katz
