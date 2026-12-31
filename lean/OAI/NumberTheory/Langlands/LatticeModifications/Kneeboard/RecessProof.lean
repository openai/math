module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Gantry
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Generate
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.MarkPrice
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-!
# Support cover from marked translations

Not all twists in the display necessarily lift through the functor.
Restrict to the submonoid that lift; this allows applying the abstract
collapse lemmas.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard

open _root_.CategoryTheory Limits DG Calibration Collapse

section
variable {C D : TriCat.{0}} {E : Type} [AddCommMonoid E]
  {A : Collapse.Action D E}

private def zone (L : Lift C A) (e : E) (n : ℕ) := L.Kill (n • e)

private lemma support (L : Lift C A) (e : E) : IsSupport (zone L e) where
  mono _ _ le _ h := Lift.Kill.nsmul_mono h le
  zero _ := Lift.kill_zero (isZero_zero _)
  retract _ _ _ f g eq h := Lift.Kill.of_retract h f g eq
  susp _ _ _ s := Lift.kill_susp s
  ext m n _ _ _ t x z := by
    rw [zone, add_smul]
    exact Lift.Kill.mid x t z
  sum n X Y x y := by
    rw [zone, Lift.kill_iff] at x y ⊢
    -- sum via naturality on source, map F
    let d := n • e
    have u := L.naturality d (biprod.inl : X ⟶ X ⊞ Y)
    have v := L.naturality d (biprod.inr : Y ⟶ X ⊞ Y)
    let := L.exact_F.additive
    nth_rw 1 [← Category.id_comp (L.arrow _ _)]
    rw [← biprod.total, Preadditive.add_comp, Category.assoc, Category.assoc, u,v]
    simp only [d, Functor.map_add, Functor.map_comp, x,y, zero_comp, comp_zero, add_zero]

private abbrev δ : ℝ := 1/1000

private lemma cover {L : Lift C A} (s : L.Lens) (e f : E) (N : ℕ)
    (both : ∀ X, L.Kill (e + f) X)
    (l : s.Toll e δ) (r : s.Toll f δ)
    (a : s.Toll (N • e) δ) (b : s.Toll (N • f) δ) :
    IsCover s.P (zone L e) (zone L f) N where
  left := support L e
  right := support L f
  cut d t y := by
    have p := d.symm.high t.1
    have q := d.symm.low t.2.1
    obtain ⟨i,j⟩ := s.retain t.2.2 p q a (by unfold δ; linarith) y.1
    obtain ⟨k,m⟩ := s.retain t.2.2 p q b (by unfold δ; linarith) y.2
    exact ⟨⟨i,k⟩,j,m⟩
  narrow x := by
    obtain ⟨K,J,t,k,j,i,h⟩ := s.split x (by linarith) (by unfold δ; norm_num)
      (by unfold δ; linarith) l r (both _)
    simp only [zone, one_smul]
    exact ⟨K,J,t,i,h,
      ⟨s.P.high_mono k.1 (by unfold δ; linarith), s.P.low_mono k.2 (by linarith)⟩,
      s.P.high_mono j.1 (by linarith), s.P.low_mono j.2 (by unfold δ; linarith)⟩

private structure Pass (A : Collapse.Action D E) (F : C ⥤ D) (d : E) where
  T : C ⥤ C
  exact : TriCat.Exact T
  s : 𝟭 _ ⟶ T
  comp (X) : ∃ i : F.obj (T.obj X) ≅ (A.T d).obj (F.obj X),
    F.map (s.app X) ≫ i.hom = A.arrow d (F.obj X)

private def range (A : Collapse.Action D E) (F : C ⥤ D) : AddSubmonoid E where
  carrier := {d | Nonempty (Pass A F d)}
  zero_mem' := ⟨⟨𝟭 _, fun _ _ _ _ _ t => t, 𝟙 _, fun X => by
    have := A.iso_zero (F.obj X)
    let i := asIso (A.arrow 0 (F.obj X))
    exact ⟨i, by simp [i]⟩⟩⟩
  add_mem' := by
    rintro d e ⟨p⟩ ⟨q⟩
    refine ⟨⟨p.T ⋙ q.T, fun _ _ _ _ _ t => q.exact (p.exact t),
      p.s ≫ Functor.whiskerLeft p.T q.s, ?_⟩⟩
    intro X
    obtain ⟨i, x⟩ := p.comp X
    obtain ⟨j, y⟩ := q.comp (p.T.obj X)
    obtain ⟨k, h⟩ := A.add d e (F.obj X)
    refine ⟨(j ≪≫ (A.T e).mapIso i) ≪≫ k.symm, ?_⟩
    change F.map (p.s.app X ≫ q.s.app _) ≫ (j.hom ≫ (A.T e).map i.hom) ≫ k.inv = _
    erw [← Category.assoc, F.map_comp, Category.assoc (F.map _), ← Category.assoc _ j.hom,
      y, ← A.naturality, ← Category.assoc _ i.hom, x, ← h, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]

private def sub (A : Collapse.Action D E) (F : C ⥤ D) :
    Collapse.Action D (range A F) where
  T d := A.T d
  s d := A.s d
  exact d := A.exact d
  iso_zero := A.iso_zero
  add d e := A.add d e
  comm d e := A.comm d e
  susp d := A.susp d
  cone d := A.cone d

private def pass (A : Collapse.Action D E) (F : C ⥤ D) (d : range A F) :
    Pass A F d := (show Nonempty (Pass A F d) from d.2).some

private def lift (A : Collapse.Action D E) (F : C ⥤ D) (g : TriCat.Exact F) :
    Lift C (sub A F) where
  T d := (pass A F d).T
  s d := (pass A F d).s
  exact d := (pass A F d).exact
  F := F
  exact_F := g
  comp d := (pass A F d).comp

private lemma result (A : Collapse.Action D E) {P : Price C} {Q : Price D} {F : C ⥤ D}
    (v : P.Display Q F) {e f : E}
    (a : Pass A F e) (b : Pass A F f)
    (z : ∀ X, A.arrow (e+f) X = 0)
    (N : ℕ)
    (de : Q.Strict Q (A.T e) δ) (df : Q.Strict Q (A.T f) δ)
    (te : Q.Strict Q (A.T (N • e)) δ) (tf : Q.Strict Q (A.T (N • f)) δ) :
    IsCover P (fun n X => A.arrow (n • e) (F.obj X) = 0)
      (fun n X => A.arrow (n • f) (F.obj X) = 0) N := by
  let s : (lift A F v.exact).Lens := ⟨P,Q,v⟩
  have t (d : range A F) (h : Q.Strict Q (A.T d) δ) : s.Toll d δ :=
    s.toll_of_target h.low
  exact cover s ⟨e,show Nonempty _ from ⟨a⟩⟩ ⟨f,show Nonempty _ from ⟨b⟩⟩ N
    (fun X => z _) (t _ de) (t _ df) (t _ te) (t _ tf)

end

variable {C D : DGCat.{0}} [Stable C] [Stable D]
  {P : Price C.triCat} {Q : Price D.triCat} {L : C ⟶ D} {r : ℝ}

private lemma showDisplay (h : L.Shows P Q r) : P.Display (Q.scale r⁻¹ 0) L.h where
  exact := L.exact
  high _ _ x := by simpa [Price.scale_high] using h.high x
  low _ _ x := by simpa [Price.scale_low] using h.low x
  charge X := by
    rw [Q.scale_Z (inv_pos.mpr h.pos)]
    have e : Q.Z (L.h.obj X) = _ := h.charge X
    rw [e]
    simp [ray, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr h.pos.ne')]

private lemma scaleLow {g : Mark D} (r : ℝ) (d : Q.Strict Q g.h δ) :
    (Q.scale r⁻¹ 0).Strict (Q.scale r⁻¹ 0) g.h δ where
  high _ _ x := by simp only [Price.scale_high, sub_zero] at *; exact d.high x
  low _ _ x := by simp only [Price.scale_low, sub_zero] at *; exact d.low x

public theorem RecessLaw.proved : RecessLaw where
  cover {C D} _ _ {E} _ {P Q L m e f a b} h := by
    obtain ⟨r,s⟩ := h.shows
    exact result h.law.action (showDisplay s) (e := e) (f := f)
      ⟨a.h,a.exact,a.relax,h.backsA⟩ ⟨b.h,b.exact,b.relax,h.backsB⟩ h.zero 20
      (scaleLow r h.lowE) (scaleLow r h.lowF) (scaleLow r h.low20E) (scaleLow r h.low20F)

end OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard
