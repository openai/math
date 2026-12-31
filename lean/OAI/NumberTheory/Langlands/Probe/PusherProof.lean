module

public import OAI.NumberTheory.Langlands.Probe.DisplayCriterion
public import Mathlib.CategoryTheory.Adjunction.Basic
import OAI.NumberTheory.Langlands.PriceCuts
public import OAI.NumberTheory.Langlands.TriCat.Stable
public import OAI.NumberTheory.Langlands.Probe.Root.PusherAPI
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
import OAI.NumberTheory.Langlands.DG.Strict.Adjoint
import OAI.NumberTheory.Langlands.DG.Underlying
import OAI.NumberTheory.Langlands.DG.Comma.CommaStable
import OAI.NumberTheory.Langlands.DG.IsComma.CommaOrth
import OAI.NumberTheory.Langlands.DG.FullStable
import OAI.NumberTheory.Langlands.TriCat.StableImage
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Rift descent

Finite-depth comonadic cut descent criterion.

Given F ⊣ R exact and comonad preserving low, one can expect
to descend cuts along F in (co)monadic situations. Here, instead
of such abstract descent or an infinite telescope construction,
we exploit finite-depth detection: cuts on the source already exist
up to coarse error, in fact exactly on the level of a set of
detectors. Iterating the comonadic approximation opens an arbitrarily
wide gap around a given cut; when the gap is large the detectors show
that the coarse cut is exact.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory Limits TriCat

variable {C D E : TriCat.{0}} {I : Type*}

/-- Coarse detectors, adapted to the source category's cutting. -/
structure Rift (F : C ⥤ D) (S : I → D ⥤ E) (U : Cuts C) (Q : Price D) (P : Cuts E)
    (k : ℝ) : Prop where
  exact (i) : Exact (S i)
  detect {X} : (∀ i, IsZero ((S i).obj X)) → IsZero X
  high {p X} : U.High p X ↔ ∀ i, P.High p ((S i).obj (F.obj X))
  low {p X} : U.Low p X → ∀ i, P.Low p ((S i).obj (F.obj X))
  upper {p X} : Q.High p X → ∀ i, P.High (p-k) ((S i).obj X)
  lower {p X} : Q.Low p X → ∀ i, P.Low (p+k) ((S i).obj X)
  saves {p X} : U.Low p X → Q.Low (p+k) (F.obj X)

namespace Rift

private def Lift (Q : Price D) (F : C ⥤ D) (p : ℝ) (Y : C) : Prop :=
  ∃ A B, C.ext A Y B ∧ Q.High p (F.obj A) ∧ Q.Low p (F.obj B) ∧
    ∀ X, Q.High p (F.obj X) → ∀ f : X ⟶ B, f = 0

variable {F : C ⥤ D} {R : D ⥤ C} {S : I → D ⥤ E}
    {U : Cuts C} {Q : Price D} {P : Cuts E} {p q k : ℝ}

private theorem gap (h : Rift F S U Q P k) (ex : Exact F)
    (g : q+k ≤ p-k) {Y : C} {H J : D}
    (hi : Q.High p H) (lo : Q.Low q J) (t : D.ext H (F.obj Y) J) :
    Lift Q F p Y := by
  obtain ⟨A,B,u,v,_,_,s⟩ := U.exists_cut (p-k) Y
  have l : Q.Low p (F.obj B) := by simpa using h.saves v
  refine ⟨A,B,s.ext,?_,l,fun X x => U.orth (h.high.mpr (h.upper x)) v⟩
  obtain ⟨a,b,t⟩ := t
  obtain ⟨c,e⟩ := Q.lift (ex s) l hi a
  obtain ⟨Z,_,z⟩ := D.cone c
  have r := z.oct_ext (ex s) (j := b) (by rw [e]; exact t)
  refine Q.high_iso hi ((z.ext.iso₁ (h.detect (fun i => ?_))).some)
  exact (IsZero.iff_id_eq_zero _).mpr (P.orth
    (P.high_right (z.ext.map (h.exact i)) (h.high.mp u i) (h.upper hi i) (by linarith))
    (P.low_left (r.map (h.exact i)) (P.low_mono (h.lower lo i) g) (h.low v i) (by linarith)) _)

private theorem lift (h : Rift F S U Q P k) (ex : Exact F) (adj : F ⊣ R)
    (stable : ∀ {p X}, Q.Low p X → Q.Low p (F.obj (R.obj X)))
    (n : ℕ) (g : q+k ≤ p-k+n) (le : q ≤ p) {Y : C} {H J : D}
    (hi : Q.High p H) (lo : Q.Low q J) (t : D.ext H (F.obj Y) J) :
    Lift Q F p Y := by
  induction n generalizing q J Y with
  | zero => exact h.gap ex (by simpa using g) hi lo t
  | succ n ih =>
    obtain ⟨_,b,t⟩ := t
    let f := adj.homEquiv Y J b
    obtain ⟨Y',_,s⟩ := C.fiber f
    have l := Q.low_mono (stable lo) le
    -- The restricted transition factors H.
    obtain ⟨c,e⟩ := Q.desc t hi l (F.map f)
    obtain ⟨Z,a,z⟩ := D.fiber c
    have tt : D.ext H (F.obj Y') Z := t.coct_ext z (by rw [e]; exact ex s)
    -- c is split monic.
    have re : c ≫ adj.counit.app J = 𝟙 _ :=
      Q.desc_ext t hi (Q.low_mono lo (by linarith)) (by
        erw [← Category.assoc,e,Category.comp_id, ← adj.homEquiv_counit]
        exact Equiv.symm_apply_apply ..)
    have zero := z.zero_iff.1.mpr ⟨_, re⟩
    have next : Q.Low (q-1) Z := by
      obtain ⟨_,sh⟩ := D.exists_loop _
      obtain ⟨_,r⟩ := z.rot' sh
      exact Q.low_of_orth fun _ high _ =>
        r.lift_zero (Q.orth high (Q.low_shift sh (stable lo) (by linarith)))
          (by rw [zero,comp_zero])

    obtain ⟨A,B',cut,u,v,orth⟩ := ih (by push_cast at g; linarith) (by linarith) next tt
    obtain ⟨B,out,w⟩ := cut.assoc s.ext
    refine ⟨A,B,out,u,Q.low_ext (w.map ex) v l, fun X x => w.right (orth X x) (fun _ => ?_)⟩
    apply (adj.homEquiv _ _).symm.injective
    exact (Q.orth x (Q.low_mono lo le) _).trans (Q.orth x (Q.low_mono lo le) _).symm

theorem display (h : Rift F S U Q P k) (ex : Exact F) (adj : F ⊣ R)
    (stable : ∀ {p X}, Q.Low p X → Q.Low p (F.obj (R.obj X))) :
    ∃ V : Price C, V.Display Q F := by
  have d (p Y) : Lift Q F p Y := by
    obtain ⟨H,J,hi,lo,t⟩ := Q.exists_cut p (F.obj Y)
    obtain ⟨n,v⟩ := exists_nat_gt (2*k)
    exact h.lift ex adj stable n (by linarith) le_rfl hi lo t
  apply displayCriterion Q ex
  · intro p X Y x y f
    obtain ⟨A,B,t,u,v,orth⟩ := d p Y
    have l := Q.low_left (t.map ex) y v (by linarith)
    have z := (IsZero.iff_id_eq_zero _).mpr (Q.orth u l _)
    obtain ⟨_,b,_,lo⟩ := U.bounded A
    have a : IsZero A := (IsZero.iff_id_eq_zero _).mpr (U.orth (h.high.mpr
      (fun i => P.high_zero b ((h.exact i).isZero z))) lo _)
    exact t.right (fun _ => a.eq_of_tgt ..) (orth X x) f
  · intro p X
    obtain ⟨A,B,t,u,v,_⟩ := d p X
    exact ⟨_,_,u,v,t⟩

end Rift
end OAI.NumberTheory.Langlands.Probe

/-!
# Access and use the adjunction along root substitution
-/

namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG
open scoped ZeroObject

section

variable {C D : Type*} [Category* C] [Category* D] (G : D ⥤ C)

def Budding (X : C) : Prop :=
  ∃ (Y : D) (η : X ⟶ G.obj Y), Stem G η

theorem budding_adj (h : ∀ X, Budding G X) :
    ∃ F, Nonempty (F ⊣ G) := by
  choose Y η t using h
  let e X Z := Equiv.ofBijective _ (t X Z)
  exact ⟨_, ⟨Adjunction.adjunctionOfEquivLeft e (by
    intro X Z Z' g f
    change _ ≫ G.map _ = (_ ≫ G.map _) ≫ _
    rw [G.map_comp,Category.assoc])⟩⟩

end

open DG.Comma in
theorem stable_budding {C D : DGCat} [Stable C] [Stable D] (G : Strict D C) :
    C.triCat.Stable (Budding G.h) := by
  let F : Strict C C := .id _
  have h := isComma F G
  let T := comma F G
  let L := (p F G).comp (T.ι h.good)
  have := T.stable_full h.stable_good
  have : L.h.Full := ⟨fun {X Y} => h.surjective X.property Y.val⟩
  refine L.exact.stable_essImage.congr (fun X => ?_)
  constructor
  · rintro ⟨Y,⟨e⟩⟩
    have a : Stem G.h (arr F G Y.val) := Y.property
    exact ⟨_,e.inv ≫ arr F G Y.val,a.of_iso e (.refl _) (by
      erw [Iso.refl_hom,G.h.map_id,Category.comp_id,Iso.hom_inv_id_assoc])⟩
  · rintro ⟨Y,η,t⟩
    exact ⟨⟨Comma.obj F G η,show Stem G.h (arr F G _) by erw [arr_obj]; exact t⟩,⟨.refl _⟩⟩

section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {G : D ⥤ C} {H : C ⥤ E} {X : C} {A : E} {η : A ⟶ H.obj X}

lemma Stem.bud (t : Stem H η) (b : Budding (G ⋙ H) A) : Budding G X := by
  obtain ⟨Y,f,g⟩ := b
  obtain ⟨u,rfl⟩ := (t (G.obj Y)).2 f
  refine ⟨Y,u,fun Z => ?_⟩
  refine ((t (G.obj Z)).of_comp_iff' _).mp ?_
  simpa only [Function.comp_def,H.map_comp,Functor.comp_map,← Category.assoc] using! g Z

end

namespace Root

variable [SeedAPI] [OrchidAPI.{0}]

lemma exists_push (d : ℕ) (T : DGCat.{0}) [Stable T] :
    Nonempty (Pusher d T) := by
  let G := harvest d T
  have h := stable_budding G
  obtain ⟨F,⟨adj⟩⟩ := budding_adj G.h <| box_peel (pt 0) _
    (fun _ z => h.via_iso ((Limits.isZero_zero _).iso z) h.zero) (fun _ x _ _ _ o _ t w =>
      h.mid t (Stem.bud o <| by
        obtain ⟨j,rfl⟩ : ∃ j, x = pt j := ⟨x (),rfl⟩
        rw [see_harvest]
        exact Orchid.exists_line ..) w)
  exact ⟨⟨F,adj,G.exact_left adj⟩⟩

open Limits

/-- Detector index. -/
structure Tine (d : ℕ) where
  j : ℤ
  lo : 0 ≤ j
  hi : j ≤ d
  y : Fin d → ℤ
  stair : Stair j y

variable [RectangleAPI.{0}] {d : ℕ} {T : DGCat.{0}} [Stable T]

omit [SeedAPI] in
lemma tines {X : rootCat d T} (z : ∀ i : Tine d, IsZero (cell X i.y)) :
    IsZero X := by
  apply box_detects (stair d 0)
  intro x hx
  obtain ⟨e,rfl⟩ : ∃ e, x = stair d 0 + e := ⟨_,(add_sub_cancel (stair d 0) x).symm⟩
  exact (RectangleAPI.law X).zero 0 (fun t l h y s => z ⟨_,by simpa,by simpa,y,s⟩) e
    (fun i => by simpa [dims] using hx i)

variable [BoxedAPI]

lemma Viable.display {U : Pusher d T} {Q P k} (v : Viable U Q P k) :
    ∃ V : Price (fieldCat d T), V.Display Q U.up := by
  obtain ⟨W,hi,lo⟩ := (BoxedAPI.boxed (one d) T).cuts (pt 0) P
  suffices Rift U.up (fun i : Tine d => see i.y) W Q P k from
    this.display U.exact U.adj v.stable
  have b (j : ℤ) (l : 0 ≤ j) (h : j ≤ d) : pt j ∈ box (one d) (pt 0) :=
    fun _ => ⟨l,by simpa [one]⟩

  exact {
    exact i := sees_exact _
    detect := tines
    high {p X} := by
      rw [hi]
      refine ⟨fun h i => (U.copies i.stair X).high P (h _ (b _ i.lo i.hi)), ?_⟩
      intro h x hx
      have := tuft_ne d
      let i : Tine d := ⟨x (),(hx ()).1,by simpa [one] using (hx ()).2,_,stair_ok ..⟩
      exact P.high_retract (U.copies i.stair X).retract.some (h i)
    low h i := (U.copies i.stair _).low P ((lo _ _).mp h _ (b _ i.lo i.hi))
    upper h _ := v.upper h _
    lower h _ := v.lower h _
    saves h := v.saves (fun j l u => (lo _ _).mp h _ (b j l u))
  }

theorem pusherAPI : PusherAPI where
  exists_up := exists_push
  desc := Viable.display
  enh {d T} _ U := by
    obtain ⟨G,_,e,_⟩ := (harvest d T).lift_left U.adj (harvest d T).enh
    rw [Strict.enh_h] at e
    exact ⟨G,e⟩

end Root
end OAI.NumberTheory.Langlands.Probe
