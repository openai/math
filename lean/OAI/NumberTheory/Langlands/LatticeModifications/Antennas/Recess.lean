module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.LowerLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Expansion.Seat

/-! # Lowering tours along seed expansion -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open _root_.CategoryTheory DG Emission Supply PIT

open Cache Cache.Freight Filter Probe

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}
    {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J} {n : T.Records}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
variable {H : Heart} {Z : DGCat.{0}} {c : Organ Z d H}
variable {o : Permit (x.machine m)} {r : Permit (y.machine n)}

variable {e : Expansion x U} {f : Expansion y V}
variable {X : house x U F m ⟶ Z} {Y : house y V F n ⟶ Z}
variable {L : house e.plus U F m ⟶ Z} {R : house f.plus V F n ⟶ Z}
variable {a : Pole e.plus U F m d s H} {b : Pole f.plus V F n d s H}

def Agrees (A : Tour c.band X ((e.base a).flute o))
    (B : Tour c.band L (a.flute o)) : Prop :=
  ∀ v, ∃ i : A.obj v ≅ B.obj (e.push.obj v),
    ∀ t h k,
      (c.scope.read t).map i.hom ≫ (B.calib t k).hom =
        (A.calib t h).hom ≫ 𝟙 _

lemma recess [PricingAPI] [PrismLaw]
    (B : Tour c.band L (a.flute o)) (sy : Sunny s)
    (hx : Powered x U F m) (he : Powered e.plus U F m)
    {δ : house x U F m ⟶ house e.plus U F m}
    (ln : Linked δ e.push) :
    ∃ A : Tour c.band (δ ≫ L) ((e.base a).flute o), Agrees A B := by
  have l : a.Lit := B.scales
  obtain ⟨t,ht⟩ := rehearsed he B
  obtain ⟨u,p⟩ := Expansion.seat t ln sy hx he l (δ.hComp L) c.good
  have hb : (e.base a).Lit := l
  obtain ⟨A,hu⟩ := perform (o := o) hx hb sy u
  refine ⟨A,fun v => ?_⟩
  obtain ⟨i,w⟩ := p (e.push.obj v)
  refine ⟨i,fun _ _ _ => ?_⟩
  rw [ht,hu]
  exact w _ _ _

omit [Serre.Available] in
private lemma lower_square {D E : Type} [SmallCategory D] [SmallCategory E]
    {W : D ⥤ E} {x x' y y' : D} {a b : E} {i : x ≅ x'} {j : y ≅ y'}
    {u : W.obj x ⟶ a} {u' : W.obj x' ⟶ a}
    {v : W.obj y ⟶ b} {v' : W.obj y' ⟶ b}
    (p : W.map i.hom ≫ u' = u ≫ 𝟙 _)
    (q : W.map j.hom ≫ v' = v ≫ 𝟙 _)
    {g : x' ⟶ y'} {h : a ⟶ b} (s : W.map g ≫ v' = u' ≫ h) :
    W.map (i.hom ≫ g ≫ j.inv) ≫ v = u ≫ h := by
  rw [Category.comp_id] at p q
  rw [← p,← q,← Category.assoc, ← W.map_comp]
  simp [s]

lemma Agrees.lifts {A : Tour c.band X ((e.base a).flute o)}
    {B : Tour c.band L (a.flute o)}
    {C : Tour c.band Y ((f.base b).flute r)}
    {D : Tour c.band R (b.flute r)}
    (p : Agrees A B) (q : Agrees C D)
    {v w g}
    (h : B.Lifts D (e.push.obj v) (f.push.obj w) g) :
    A.Lifts C v w g := by
  obtain ⟨z,u⟩ := h
  obtain ⟨i,hi⟩ := p v
  obtain ⟨j,hj⟩ := q w
  exact ⟨_,u.mono fun t hu h k =>
    lower_square (hi t h h) (hj t k k) (hu h k)⟩

omit [Serre.Available] in
theorem lowerLaw [PricingAPI] [PrismLaw] : LowerLaw where
  lower e f := by
    intro δ δ' a b L R t o r sy hx hy he hf ln ln' w
    obtain ⟨A,p⟩ := recess w.A sy hx he ln
    obtain ⟨B,q⟩ := recess w.D sy hy hf ln'
    exact ⟨w.organ,A,B,
      fun _ _ _ h => p.lifts p (w.bridge.left _ _ _ h),
      fun _ _ _ h => q.lifts q (w.bridge.right _ _ _ h),
      fun _ _ _ h => p.lifts q (w.bridge.lifts _ _ _ h)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
