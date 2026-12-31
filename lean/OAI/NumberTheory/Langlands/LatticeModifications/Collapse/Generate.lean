module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Action
public import OAI.NumberTheory.Langlands.Price.CompareDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.SupportLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.SupportUtil
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.Euler.Taylor

/-!
# Watching a lift through one display
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse

variable {D C : TriCat.{0}} {E : Type} [AddCommMonoid E] {A : Action C E}

namespace Lift

/-- One price and compatible display for a lift. -/
structure Lens (L : Lift D A) where
  P : Price D
  Q : Price C
  display : P.Display Q L.F

variable {L : Lift D A}

/-- An upper phase bound for a twist. Only the upper bound is needed for a split. -/
def Lens.Toll (s : L.Lens) (d : E) (δ : ℝ) : Prop :=
  ∀ ⦃p X⦄, s.P.Low p X → s.P.Low (p+δ) ((L.T d).obj X)

/-- Arbitrarily cheap twists (e.g., at high polarization). -/
def Plenty (L : Lift D A) : Prop :=
  ∀ (r : List E) ⦃δ : ℝ⦄, 0 < δ → ∃ s : L.Lens, ∀ d ∈ r, s.Toll d δ

end Lift
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse

end

/-!
# Killing and support
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open CategoryTheory Limits

variable {D C : TriCat.{0}} {E : Type} [AddCommMonoid E] {A : Action C E}

namespace Action

variable {d e : E} {X Y Z : C}

theorem add_zero_iff (d e : E) (X : C) :
    A.arrow (d + e) X = 0 ↔ A.arrow d X ≫ A.arrow e _ = 0 := by
  obtain ⟨i, hi⟩ := A.add d e X
  rw [← cancel_mono i.hom, hi, zero_comp]

theorem of_retract (h : A.arrow d Y = 0)
    (i : X ⟶ Y) (p : Y ⟶ X) (s : i ≫ p = 𝟙 X) :
    A.arrow d X = 0 := by
  rw [← Category.id_comp (A.arrow d X), ← s, Category.assoc, A.naturality d p,
    h, zero_comp, comp_zero]

theorem zero_iso (h : A.arrow d X = 0) (i : X ≅ Y) :
    A.arrow d Y = 0 :=
  of_retract h i.inv i.hom i.inv_hom_id

theorem zero_mid (t : C.ext X Y Z) (x : A.arrow d X = 0) (z : A.arrow e Z = 0) :
    A.arrow (d + e) Y = 0 := by
  obtain ⟨i, p, t⟩ := t
  obtain ⟨f, hf⟩ := t.desc (show i ≫ A.arrow d Y = 0 by rw [A.naturality, x, zero_comp])
  apply (add_zero_iff ..).mpr
  rw [← hf, Category.assoc, A.naturality e f, z, zero_comp, comp_zero]

theorem twist (e : E) (h : A.arrow d X = 0) :
    A.arrow d ((A.T e).obj X) = 0 := by
  obtain ⟨i, hi⟩ := A.comm d e X
  rw [← cancel_mono i.hom, hi, h, (A.exact e).map_zero, zero_comp]

end Action

namespace Lift

variable {L : Lift D A} {X Y Z : D} {d e : E}

theorem kill_iff : L.Kill d X ↔ L.F.map (L.arrow d X) = 0 := by
  obtain ⟨i, hi⟩ := L.comp d X
  rw [← cancel_mono i.hom, hi, zero_comp]; rfl

theorem map_chain : L.Kill (d + e) X →
    L.F.map (L.arrow d X) ≫ L.F.map (L.arrow e _) = 0 := by
  intro h
  obtain ⟨i, hi⟩ := L.comp d X
  obtain ⟨j, hj⟩ := L.comp e ((L.T d).obj X)
  rw [← cancel_mono j.hom, Category.assoc, hj, zero_comp]
  rw [← cancel_mono ((A.T e).map i.hom), Category.assoc, ← A.naturality,
    ← Category.assoc, hi, zero_comp]
  exact (Action.add_zero_iff ..).mp h

theorem Kill.map (h : L.Kill d X) : L.F.map (L.arrow d X) = 0 := kill_iff.mp h

theorem Kill.iso (h : L.Kill d X) (i : X ≅ Y) : L.Kill d Y :=
  Action.zero_iso h (L.F.mapIso i)

theorem Kill.of_retract (h : L.Kill d Y)
    (i : X ⟶ Y) (p : Y ⟶ X) (s : i ≫ p = 𝟙 X) : L.Kill d X :=
  Action.of_retract h _ _ (by rw [← L.F.map_comp i p, s, L.F.map_id])

theorem kill_susp (s : D.susp X Y) : L.Kill d X ↔ L.Kill d Y := A.susp _ (s.map L.exact_F)

theorem kill_zero (z : IsZero X) : L.Kill d X := (L.exact_F.isZero z).eq_of_src ..

theorem Kill.twist (h : L.Kill d X) (e : E) : L.Kill d ((L.T e).obj X) :=
  Action.zero_iso (Action.twist e h) (L.comp e X).choose.symm

theorem Kill.mid (x : L.Kill d X) (t : D.ext X Y Z) (z : L.Kill e Z) :
    L.Kill (d + e) Y := Action.zero_mid (t.map L.exact_F) x z

theorem Kill.add (h : L.Kill d X) (e : E) : L.Kill (d + e) X :=
  (Action.add_zero_iff ..).mpr (by
    rw [show A.arrow d (L.F.obj X) = 0 from h, zero_comp])

theorem Kill.nsmul_mono {n m : ℕ} (h : L.Kill (n • d) X) (le : n ≤ m) :
    L.Kill (m • d) X := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [add_smul]; exact h.add _

theorem kill_cone {g : (L.T d).obj X ⟶ Y} (t : D.tri (L.arrow d X) g) :
    L.Kill (d + d) Y := by
  obtain ⟨i, hi⟩ := L.comp d X
  apply A.cone (g := i.inv ≫ L.F.map g)
  exact (L.exact_F t).of_iso (Iso.refl _) i (Iso.refl _) (by simpa) (by simp)

theorem Kill.supported (h : L.Kill d X) : L.Supported d X := ⟨1, one_pos, by simpa⟩

theorem supported_zero (z : IsZero X) : L.Supported d X := (kill_zero z).supported

theorem supported_susp (s : D.susp X Y) : L.Supported d X ↔ L.Supported d Y :=
  exists_congr fun _ => and_congr_right' (kill_susp s)

theorem Supported.mid (x : L.Supported d X) (t : D.ext X Y Z) (z : L.Supported d Z) :
    L.Supported d Y := by
  obtain ⟨n, hn, x⟩ := x
  obtain ⟨m, hm, z⟩ := z
  exact ⟨n+m, by omega, by rw [add_smul]; exact x.mid t z⟩

theorem Supported.left (y : L.Supported d Y) (t : D.ext X Y Z) (z : L.Supported d Z) :
    L.Supported d X := by
  obtain ⟨W, s⟩ := D.exists_loop Z
  exact ((supported_susp s).mpr z).mid (t.rot' s) y

theorem Supported.right (x : L.Supported d X) (t : D.ext X Y Z) (y : L.Supported d Y) :
    L.Supported d Z := by
  obtain ⟨W, s⟩ := D.exists_susp X
  exact y.mid (t.rot s) ((supported_susp s).mp x)

theorem Supported.twist (x : L.Supported d X) (e : E) :
    L.Supported d ((L.T e).obj X) := by
  obtain ⟨n, hn, x⟩ := x
  exact ⟨n, hn, x.twist e⟩

theorem Supported.iso (x : L.Supported d X) (i : X ≅ Y) : L.Supported d Y := by
  obtain ⟨n, hn, x⟩ := x
  exact ⟨n, hn, x.iso i⟩

theorem Supported.mono (x : L.Supported d X) (h : Dom d e) : L.Supported e X := by
  obtain ⟨n, hn, x⟩ := x
  obtain ⟨m, f, hf⟩ := h
  have y : L.Kill ((n*m) • e) X := by
    rw [mul_smul, ← hf, smul_add]
    exact x.add _
  exact ⟨n*m+1, Nat.succ_pos _, y.nsmul_mono (Nat.le_succ _)⟩

theorem Supported.of_retract (h : L.Supported d Y)
    (i : X ⟶ Y) (p : Y ⟶ X) (s : i ≫ p = 𝟙 X) : L.Supported d X := by
  obtain ⟨n, hn, y⟩ := h
  exact ⟨n, hn, y.of_retract i p s⟩

theorem supported_cone {g : (L.T d).obj X ⟶ Y} (t : D.tri (L.arrow d X) g) :
    L.Supported d Y :=
  ⟨2, by decide, by rw [two_smul]; exact kill_cone t⟩

theorem stable (L : Lift D A) (d) : D.Stable (L.Supported d) where
  zero := supported_zero (isZero_zero _)
  left t y := y.left t
  mid t x := x.mid t
  right t x := x.right t

theorem stable_joint (L : Lift D A) (r : List E) : D.Stable (Joint L.Supported r) := by
  induction r with
  | nil => exact TriCat.stable_true
  | cons d _ ih => exact (L.stable d).and ih

end Lift
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse

end

/-!
# Splitting a narrow layer between two supports

The main step is `Lens.split`. It uses a cut on the fiber of the first
effective map. The phase threshold is chosen so the second piece *also*
inherits a killing. Both pieces remain in a slightly expanded band.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open CategoryTheory Limits

variable {D C : TriCat.{0}} {E : Type} [AddCommMonoid E] {A : Action C E}

namespace Lift
namespace Lens

variable {L : Lift D A} {d e : E} {X Y Z : D} {a b δ : ℝ}

theorem Toll.mono {s : L.Lens} (h : s.Toll d δ) {ε} (le : δ ≤ ε) : s.Toll d ε :=
  fun _ _ x => s.P.low_mono (h x) (by linarith)

theorem toll_of_target (s : L.Lens)
    (h : ∀ ⦃p X⦄, s.Q.Low p X → s.Q.Low (p+δ) ((A.T d).obj X)) : s.Toll d δ :=
  fun _ X x => s.display.low_iff.mp
    (s.Q.low_iso (h (s.display.low x)) (L.comp d X).choose.symm)

/-- If source is high and cone of the map is not too high, vanishing
of the effective map after that map forces vanishing. -/
theorem kills_left (s : L.Lens) {i : X ⟶ Y} {p : Y ⟶ Z} (t : D.tri i p)
    (x : s.P.High a X) (z : s.P.Low b Z)
    (h : s.Toll d δ) (le : b+δ ≤ a+1)
    (w : L.F.map (i ≫ L.arrow d Y) = 0) : L.Kill d X := by
  rw [L.naturality, L.F.map_comp] at w
  rw [kill_iff]
  exact s.Q.lift_ext (L.exact_F (L.exact d t))
    (s.display.low (s.P.low_mono (h z) le)) (s.display.high x) (w.trans (zero_comp ..).symm)

/-- Both pieces retain a killing whenever the cross-overlap fits in one turn.
This works even for kills other than the ones used in a split. -/
theorem retain (s : L.Lens) (t : D.ext X Y Z)
    (x : s.P.High a X) (z : s.P.Low b Z)
    (h : s.Toll d δ) (le : b+δ ≤ a+1)
    (k : L.Kill d Y) : L.Kill d X ∧ L.Kill d Z := by
  obtain ⟨i, p, t⟩ := t
  refine ⟨s.kills_left t x z h le (by rw [L.F.map_comp, k.map, comp_zero]), ?_⟩
  rw [kill_iff]
  apply s.Q.desc_ext (L.exact_F t) (s.display.high x) (s.display.low (s.P.low_mono (h z) le))
  rw [← L.F.map_comp, L.naturality, L.F.map_comp, k.map, zero_comp, comp_zero]

theorem cut (s : L.Lens) (t : s.P.IsCut a X Y Z)
    (h : s.Toll d 1) (k : L.Kill d Y) : L.Kill d X ∧ L.Kill d Z :=
  s.retain t.ext t.high t.low h le_rfl k

theorem actual (s : L.Lens) (x : s.P.Ioc a b X)
    (h : s.Toll d δ) (le : b+δ ≤ a+1)
    (k : L.Kill d X) : L.arrow d X = 0 :=
  s.display.short_zero x.1 (s.P.low_mono (h x.2) le) k.map

/-- Split at two effective directions, widening one endpoint in each child.
Only requires the price pair in the given lens. -/
theorem split (s : L.Lens) (x : s.P.Ioc a b X) (ab : a ≤ b) (nn : 0 ≤ δ)
    (gap : b + 3*δ ≤ a + 1)
    (hd : s.Toll d δ) (he : s.Toll e δ)
    (k : L.Kill (d + e) X) :
    ∃ K J : D, D.ext K X J ∧ s.P.Ioc (a-δ) b K ∧ s.P.Ioc a (b+δ) J ∧
      L.Kill d K ∧ L.Kill e J := by
  obtain ⟨R, f, t⟩ := D.fiber (L.arrow d X)
  obtain ⟨K, Z, kh, zl, i, p, u⟩ := s.P.exists_cut (a-δ) R
  obtain ⟨J, g, v⟩ := D.cone (i ≫ f)
  obtain ⟨_, q, w, _, gq⟩ := u.oct t v
  have jl := s.P.low_ext w.ext (s.P.low_mono zl (by linarith : a-δ ≤ b+δ)) (hd x.2)
  have jh := s.P.high_right v.ext x.1 kh (by linarith)
  refine ⟨K, J, v.ext, ⟨kh, s.P.low_left v.ext x.2 jl (by linarith)⟩, ⟨jh, jl⟩, ?_, ?_⟩
  · apply s.kills_left v kh jl hd (by linarith)
    rw [Category.assoc, t.comp, comp_zero, L.exact_F.map_zero]
  · -- Vanishing after `g` implies vanishing on J of q ≫ arrow e Y.
    have z : L.F.map (q ≫ L.arrow e _) = 0 := by
      apply s.Q.desc_ext (L.exact_F v) (s.display.high kh)
        (s.display.low (s.P.low_mono (he (hd x.2)) (by linarith)))
      rw [← L.F.map_comp, ← Category.assoc, gq, L.F.map_comp, map_chain k, comp_zero]
    rw [L.naturality, L.F.map_comp] at z
    have ez : s.P.Low a ((L.T e).obj Z) := by simpa using he zl
    exact kill_iff.mpr ((L.exact_F (L.exact e w)).lift_zero
      (s.Q.orth (s.display.high jh) (s.display.low ez)) z)

end Lens
end Lift
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse

end

/-!
# Generation and gluing of supports
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open CategoryTheory Limits

variable {D C : TriCat.{0}} {E : Type} [AddCommMonoid E] {A : Action C E}

namespace Lift

variable {L : Lift D A} {d e : E} {X Y Z : D} {r : List E}

theorem Lens.retain_joint {a b δ : ℝ} (s : L.Lens) (t : D.ext X Y Z)
    (x : s.P.High a X) (z : s.P.Low b Z)
    (h : ∀ d ∈ r, s.Toll d δ) (le : b+δ ≤ a+1)
    (k : Joint L.Kill r Y) : Joint L.Kill r X ∧ Joint L.Kill r Z :=
  ⟨Joint.iff_forall.mpr fun _ hd => (s.retain t x z (h _ hd) le (k.get hd)).1,
   Joint.iff_forall.mpr fun _ hd => (s.retain t x z (h _ hd) le (k.get hd)).2⟩

theorem Lens.induction (s : L.Lens) (h : ∀ d ∈ r, s.Toll d 1)
    (R : D → Prop) {δ : ℝ} (hδ : 0 < δ)
    (small : ∀ a b X, a < b → b ≤ a+δ → s.P.Ioc a b X → Joint L.Kill r X → R X)
    (step : ∀ p X Y Z, s.P.IsCut p X Y Z →
      Joint L.Kill r X → Joint L.Kill r Y → Joint L.Kill r Z → R X → R Z → R Y)
    (Y) : Joint L.Kill r Y → R Y := by
  refine s.P.induction (R := fun X => Joint L.Kill r X → R X) hδ small ?_ Y
  intro p X Y Z t rx rz y
  obtain ⟨x, z⟩ := s.retain_joint t.ext t.high t.low h le_rfl y
  exact step p X Y Z t x y z (rx x) (rz z)

theorem power_list (x : Joint L.Supported r X) :
    ∃ l : List E, Joint L.Kill l X ∧ Joint L.Kill l ≤ Joint L.Supported r := by
  induction r with
  | nil => exact ⟨[], trivial, fun _ _ => trivial⟩
  | cons d r ih =>
    obtain ⟨n, hn, xd⟩ := x.1
    obtain ⟨l, xl, le⟩ := ih x.2
    exact ⟨(n • d) :: l, ⟨xd, xl⟩, fun _ y => ⟨⟨n, hn, y.1⟩, le _ y.2⟩⟩

namespace Plenty

variable (h : L.Plenty)
include h

theorem gen_split (P : D → Prop)
    (step : ∀ ⦃X Y Z⦄, P X → P Z → D.ext X Y Z → P Y)
    (left : Joint L.Supported (d :: r) ≤ P)
    (right : Joint L.Supported (e :: r) ≤ P) :
    Joint L.Supported ((d+e) :: r) ≤ P := by
  intro X x
  obtain ⟨n, hn, xde⟩ := x.1
  rw [smul_add] at xde
  obtain ⟨l, xl, le⟩ := power_list x.2
  let d' := n • d
  let e' := n • e
  obtain ⟨s, toll⟩ := h (d' :: e' :: (d'+e') :: l) (δ := 1/5) (by norm_num)
  simp only [List.forall_mem_cons] at toll
  obtain ⟨td, te, ts, tl⟩ := toll
  have cheap : ∀ g ∈ (d'+e') :: l, s.Toll g 1 := by
    rw [List.forall_mem_cons]
    exact ⟨ts.mono (by norm_num), fun g hg => (tl g hg).mono (by norm_num)⟩
  refine s.induction cheap P (δ := 1/5) (by norm_num) ?_
    (fun _ _ _ _ t _ _ _ rx rz => step rx rz t.ext) X ⟨xde, xl⟩
  intro a b Y ab bw y k
  obtain ⟨K, J, t, ky, jy, kd, je⟩ := s.split y ab.le (by norm_num : (0:ℝ) ≤ 1/5)
    (by linarith) td te k.1
  obtain ⟨kl, jl⟩ := s.retain_joint t ky.1 jy.2 tl (by linarith) k.2
  exact step (left K ⟨⟨n, hn, kd⟩, le K kl⟩) (right J ⟨⟨n, hn, je⟩, le J jl⟩) t

/-- Each support is extension generated by objects where a section
(at a positive multiple) genuinely vanishes upstairs. -/
theorem gen_actual (P : D → Prop)
    (step : ∀ ⦃X Y Z⦄, P X → P Z → D.ext X Y Z → P Y)
    (actual : ∀ X (n : ℕ), 0 < n → L.arrow (n • d) X = 0 → P X) :
    L.Supported d ≤ P := by
  intro X x
  obtain ⟨n, hn, k⟩ := x
  obtain ⟨s, toll⟩ := h [n • d] (δ := 1/2) (by norm_num)
  refine s.induction (r := [n • d]) (fun _ he => (toll _ he).mono (by norm_num))
    P (δ := 1/2) (by norm_num) ?_
    (fun _ _ _ _ t _ _ _ rx rz => step rx rz t.ext) X ⟨k, trivial⟩
  exact fun _ _ _ _ _ y k => actual _ n hn
    (s.actual y (toll _ List.mem_cons_self) (by linarith) k.1)

/-- Erase any arrow out of a supported object, by changing the target by an
arrow whose cone is itself supported. Keep any other supports of the target. -/
theorem erase (x : L.Supported d X) (r : List E) :
    ∀ Y, Joint L.Supported r Y → ∀ f : X ⟶ Y,
      ∃ (Z W : D) (q : Y ⟶ Z) (p : Z ⟶ W), D.tri q p ∧
        Joint L.Supported r Z ∧ L.Supported d W ∧ f ≫ q = 0 := by
  refine h.gen_actual (d := d)
    (fun X => ∀ Y, Joint L.Supported r Y → ∀ f : X ⟶ Y,
      ∃ (Z W : D) (q : Y ⟶ Z) (p : Z ⟶ W), D.tri q p ∧
        Joint L.Supported r Z ∧ L.Supported d W ∧ f ≫ q = 0) ?_ ?_ X x
  · rintro X Y Z ex ez ⟨i, p, t⟩ B b f
    obtain ⟨B₁, W₁, q₁, _, t₁, b₁, w₁, h₁⟩ := ex B b (i ≫ f)
    obtain ⟨g, hg⟩ := t.desc ((Category.assoc i f q₁).symm.trans h₁)
    obtain ⟨B₂, W₂, q₂, _, t₂, b₂, w₂, h₂⟩ := ez B₁ b₁ g
    obtain ⟨W, j, u⟩ := D.cone (q₁ ≫ q₂)
    exact ⟨B₂, W, _, j, u, b₂, w₁.mid (t₁.oct_ext t₂ u) w₂, by
      rw [← Category.assoc, ← hg, Category.assoc, h₂, comp_zero]⟩
  · intro X n _ k Y y f
    obtain ⟨W, p, t⟩ := D.cone (L.arrow (n • d) Y)
    exact ⟨_, W, _, p, t, Joint.iff_forall.mpr (fun _ he => (y.get he).twist _),
      (supported_cone t).mono (Dom.nsmul _ _),
      by rw [L.naturality, k, zero_comp]⟩

theorem factor (x : L.Supported d X) (y : Joint L.Supported r Y) (f : X ⟶ Y) :
    ∃ Z : D, ∃ (i : X ⟶ Z) (p : Z ⟶ Y), Joint L.Supported (d :: r) Z ∧ i ≫ p = f := by
  obtain ⟨_, W, q, _, t, b, w, z⟩ := h.erase x r Y y f
  obtain ⟨Z, p, u⟩ := D.fiber q
  obtain ⟨i, hi⟩ := u.lift z
  exact ⟨Z, i, p, ⟨(supported_susp (u.susp t)).mpr w, (stable_joint L r).left u.ext y b⟩, hi⟩

theorem law : SupportLaw D L.Supported where
  zero := by
    rintro X ⟨n, _, k⟩
    obtain ⟨s, _⟩ := h [] (δ := 1) one_pos
    apply s.display.isZero_iff.mp
    rw [smul_zero] at k
    have := A.iso_zero (L.F.obj X)
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← cancel_mono (A.arrow 0 (L.F.obj X)), Category.id_comp, zero_comp]
    exact k
  stable := L.stable
  mono le _ x := x.mono le
  glue r d e := {
    stable := L.stable_joint _
    stable₁ := L.stable_joint _
    stable₂ := L.stable_joint _
    left := fun _ x => ⟨x.1.mono (Dom.left _ _), x.2⟩
    right := fun _ x => ⟨x.1.mono (Dom.right _ _), x.2⟩
    gen := h.gen_split
    cross := by
      intro X Y x y f
      obtain ⟨Z, i, p, ⟨d', ez, rz⟩, eq⟩ := h.factor x.1 y f
      exact ⟨Z, i, p, ⟨d', rz⟩, ⟨ez, rz⟩, eq⟩
  }

open Lab Euler in
theorem readLaw {ι : Type} [Finite ι] (v : E → ι → ℝ) (χ : D → MvPolynomial ι ℂ)
    (add : ∀ {X Y Z}, D.ext X Y Z → χ Y = χ X + χ Z)
    (shift : ∀ d X, χ ((L.T d).obj X) = shiftBy (rc (v d)) (χ X)) :
    ReadLaw D L.Supported v χ where
  toSupportLaw := h.law
  add := add
  factor r d B vanish X x := by
    obtain ⟨Y, g, t⟩ := D.cone (L.arrow d X)
    have y := (L.stable_joint r).right t.ext x
      (Joint.iff_forall.mpr (fun _ he => (x.get he).twist d))
    rw [diff_mul, ← shiftBy_eq_iff, ← diff_shiftBy, ← shift, add t.ext, map_add,
      vanish Y ⟨supported_cone t, y⟩, add_zero]

end Plenty
end Lift
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse

end

/-!
## Action constructor

It suffices that after rotating a section through three triangles one
again has the section (as follows for an enhanced natural section).
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open CategoryTheory Limits

variable {C : TriCat.{0}} {E : Type}

namespace RawAction

variable (R : RawAction C E)

/-- Each section admits a suspension chain ending again in the section. -/
@[expose] def Step : Prop :=
  ∀ d X, ∃ (Y Z : C) (g : (R.T d).obj X ⟶ Y) (h : Y ⟶ Z),
    C.tri (R.arrow d X) g ∧ C.tri g h ∧ C.tri h (R.arrow d Z)

/-- Self-centrality. -/
@[expose] def Self : Prop :=
  ∀ d X, R.arrow d ((R.T d).obj X) = (R.T d).map (R.arrow d X)

theorem arrow_zero_iso {d : E} {X Y : C} (x : R.arrow d X = 0) (i : X ≅ Y) :
    R.arrow d Y = 0 := by
  rw [← cancel_epi i.hom, R.naturality, x, zero_comp, comp_zero]

variable {R}

theorem Step.susp (s : R.Step) (d : E) {X Y} (t : C.susp X Y) :
    R.arrow d X = 0 ↔ R.arrow d Y = 0 := by
  obtain ⟨_, Z, _, _, a, b, c⟩ := s d X
  obtain ⟨i⟩ := (a.susp b).iso t
  exact (a.shift_zero b c).trans
    ⟨fun h => R.arrow_zero_iso h i, fun h => R.arrow_zero_iso h i.symm⟩

theorem Step.cone [AddCommMonoid E] (s : R.Step) (self : R.Self)
    (add : ∀ d e X, ∃ i : (R.T (d+e)).obj X ≅ (R.T e).obj ((R.T d).obj X),
      R.arrow (d+e) X ≫ i.hom = R.arrow d X ≫ R.arrow e _)
    (d : E) {X Y} {g : (R.T d).obj X ⟶ Y} (t : C.tri (R.arrow d X) g) :
    R.arrow (d+d) Y = 0 := by
  obtain ⟨W, Z, g', h, a, b, c⟩ := s d X
  obtain ⟨i, _⟩ := a.cone_iso t
  refine R.arrow_zero_iso ?_ i
  obtain ⟨j, hj⟩ := add d d W
  rw [← cancel_mono j.hom, hj, zero_comp]
  have e : g' ≫ R.arrow d W = 0 := by
    rw [R.naturality, self, ← Functor.map_comp, a.comp, (R.exact d).map_zero]
  obtain ⟨p, hp⟩ := b.desc e
  nth_rw 1 [← hp]
  rw [Category.assoc, R.naturality, ← Category.assoc, c.comp, zero_comp]

end RawAction
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
