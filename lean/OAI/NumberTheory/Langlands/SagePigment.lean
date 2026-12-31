module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Easel
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
import OAI.NumberTheory.Langlands.AG.EQC.Dual

/-! # Color comparison via basis sections -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}

namespace EQC

/-- Frame with transport rule. -/
structure Pigment (M : EQC G) (χ : ∀ {A : CommAlgCat.{0} k}, G.arr A → Aˣ)
    extends M.val.Sec where
  bij {A} (x : X A) : Function.Bijective (fun a : A => a • toSec.eval x)
  shift {A} {x y : X A} {b} (e : G.Edge b x y) :
    M.act e (toSec.eval x) = (χ b).val • toSec.eval y

namespace Pigment

variable {χ χ' : ∀ {A : CommAlgCat.{0} k}, G.arr A → Aˣ}
    {M N : EQC G}

lemma changeFrame (s : Pigment M χ) (t : Pigment N χ') :
    ∃ i : M.val ≅ N.val, ∀ {A} (x : X A), i.hom.app x (s.eval x) = t.eval x := by
  have hs : IsIso s.toSec.hom := QC.isIso_of_app_bijective _ fun _ x => s.bij x
  have ht : IsIso t.toSec.hom := QC.isIso_of_app_bijective _ fun _ x => t.bij x
  let i := (asIso s.toSec.hom).symm ≪≫ asIso t.toSec.hom
  have e : s.toSec.hom ≫ i.hom = t.toSec.hom := by simp [i]
  exact ⟨i, fun x => by simpa using congrArg (fun f => f.app x (1 : _)) e⟩

lemma changeEquiv (s : Pigment M χ) (t : Pigment N χ) :
    ∃ i : M ≅ N, ∀ {A} (x : X A), i.hom.hom.app x (s.eval x) = t.eval x := by
  obtain ⟨i,h⟩ := s.changeFrame t
  let j : M ⟶ N := ⟨i.hom, by
    intro A x y b e v
    obtain ⟨a,rfl⟩ := (s.bij x).2 v
    simp [s.shift,t.shift,h]⟩
  have : IsIso j := by
    have : IsIso ((forget G).map j) := inferInstanceAs (IsIso i.hom)
    exact isIso_of_reflects_iso j (forget G)
  exact ⟨asIso j,h⟩

open QC hiding unit

lemma test {E : EQC.Bund G} (s : Pigment E.obj χ)
    {A} (x : X A) {v w : (EQC.homObj E N).val.obj x}
    (h : happ v (s.eval x) = happ w (s.eval x)) : v = w :=
  happ_ext fun m => by
    obtain ⟨a,rfl⟩ := (s.bij x).2 m
    rw [happ_smul,happ_smul,h]

lemma hom {E : EQC.Bund G} (s : Pigment E.obj χ) (t : Pigment N χ') :
    ∃ w : Pigment (EQC.homObj E N) (fun b => χ' b / χ b),
      ∀ {A} (x : X A), happ (w.eval x) (s.eval x) = t.eval x := by
  obtain ⟨i,h⟩ := s.changeFrame t
  let w := homNote E.val i.hom
  change ∀ {A} (x : X A), happ (w.eval x) (s.eval x) = t.eval x at h
  refine ⟨⟨w,?_,?_⟩,h⟩
  · intro A x
    constructor
    · intro a b e
      refine (t.bij x).1 ?_
      rw [← h]; exact congrArg (fun v => happ v (s.eval x)) e
    · intro v
      obtain ⟨a,ha⟩ := (t.bij x).2 (happ v (s.eval x))
      exact ⟨a,test s x (by rw [smul_happ,h]; exact ha)⟩
  · intro A x y b e
    refine test s y ?_
    have u := happ_act E N e (w.eval x) (s.eval x)
    rw [h,s.shift,t.shift,happ_smul] at u
    rw [smul_happ,h,div_eq_inv_mul,Units.val_mul,mul_smul,←u]
    rw [←mul_smul,Units.inv_mul,one_smul]

lemma dual {L : ELine G} (s : Pigment L.sheaf χ) :
    ∃ w : Pigment L.dual.sheaf (fun b => 1 / χ b),
      ∀ {A} (x : X A), happ (w.eval x) (s.eval x) = (1 : A) := by
  let i : Pigment (unit G) (fun _ => 1) := {
    eval := fun {_} x => (1 : _)
    naturality := fun φ _ => map_one φ.hom
    bij := fun _ => by simp; exact Function.bijective_id
    shift := fun _ => by simp
  }
  exact s.hom (E := L.bund) i

end EQC.Pigment

namespace EStamp
open EQC

variable {c : ∀ {A : CommAlgCat.{0} k}, X A → A}
    {χ : ∀ {A : CommAlgCat.{0} k}, G.arr A → Aˣ}

lemma Color.same {u v : EStamp G} (hu : u.Color c χ) (hv : v.Color c χ) :
    u.Same v := by
  obtain ⟨a,ha,r,s⟩ := hu
  obtain ⟨b,hb,r',s'⟩ := hv
  let p : Pigment _ χ := ⟨a,ha,s⟩
  let q : Pigment _ χ := ⟨b,hb,s'⟩
  obtain ⟨i,h⟩ := p.changeEquiv q
  change ∀ {A} (x : X A), i.hom.hom.app x (a.eval x) = b.eval x at h
  refine ⟨i, ?_⟩
  ext A x m
  obtain ⟨y,rfl⟩ := (ha x).2 m
  simp [h,r,r']

lemma color_secStamp {L : ELine G} (s) (h)
    (w : Pigment L.sheaf χ)
    (hw : ∀ {A} (x : X A), s.eval x = c x • w.eval x) :
    (L.secStamp s h).Color c (fun b => 1 / χ b) := by
  obtain ⟨z,hz⟩ := w.dual
  refine ⟨z.toSec,z.bij,?_,z.shift⟩
  intro A x
  change QC.happ (z.eval x) (s.eval x) = _
  rw [hw,QC.happ_smul,hz]
  exact mul_one _

end OAI.NumberTheory.Langlands.AG.EStamp

namespace OAI.NumberTheory.Langlands.LatticeModifications.uGear
open AG uAtlas EQC

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
  {A B : List (Step n E)} {x y : Step n E} {l m : ℕ∞}
  {h : Room (A ++ ([x,y] ++ B)) l m}
  {h' : Room (A ++ ([y,x] ++ B)) l m}
  {hl : 0 < l}
  {X : Space k} {G : GD X}
  {c : ∀ {R : CommAlgCat.{0} k}, X R → R}
  {χ χ' : ∀ {R : CommAlgCat.{0} k}, G.arr R → Rˣ}

lemma color_sepia {f} {u : G.Map (bottleGD p k σ h h') f}
    (hy : y.rank = 1)
    (s : Pigment ((pull u).obj (page p k σ h h' hl y.down)) χ)
    (t : Pigment ((pull u).obj (page p k σ h h' hl (!y.down))) χ')
    (e : ∀ {R} (z : X R),
      (dab p k σ h h' hl y.down).hom.app (f.app z) (s.eval z) = c z • t.eval z) :
    ((sepia p k σ h h' hl hy).pull u).Color c (fun b => χ b / χ' b) := by
  let L := sepiaInk p k σ h h' hl hy
  obtain ⟨w,hw⟩ := s.hom (E := (pageBund p k σ h h' hl y.down).pull u) t
  let w' : Pigment (L.pull u).sheaf (fun b => χ' b / χ b) := w
  let b : (L.pull u).sheaf.val.Sec := (blot h h' hl y.down).pull f
  have hs {R} {v v' : X R} {a} (edge : G.Edge a v v') :
      (L.pull u).sheaf.act edge (b.eval v) = b.eval v' :=
    act_blot h h' hl (edge.push u) y.down
  have hb {R} (z : X R) : b.eval z = c z • w'.eval z :=
    Pigment.test (E := (pageBund p k σ h h' hl y.down).pull u)
      (N := (pull u).obj (page p k σ h h' hl (!y.down))) s z
      ((e z).trans (congrArg (c z • ·) (hw z).symm))
  have hc := EStamp.color_secStamp (L := L.pull u) b hs w' hb
  simp only [one_div,inv_div] at hc
  exact hc


variable (p k σ h h' hl) in
@[expose] def Smear
    {R} (z : uGear p k σ A [x,y] [y,x] B l R)
    (s : (page p k σ h h' hl false).val.obj z)
    (t : (page p k σ h h' hl true).val.obj z)
    (d : R) : Prop :=
  if y.down then (dab p k σ h h' hl true).hom.app z t = d • s
  else (dab p k σ h h' hl false).hom.app z s = d • t

lemma color_smear {f} {u : G.Map (bottleGD p k σ h h') f}
    (hy : y.rank = 1)
    (s : Pigment ((pull u).obj (page p k σ h h' hl false)) χ)
    (t : Pigment ((pull u).obj (page p k σ h h' hl true)) χ')
    (e : ∀ {R} (z : X R),
      Smear p k σ h h' hl (f.app z) (s.eval z) (t.eval z) (c z)) :
    ((sepia p k σ h h' hl hy).pull u).Color c
      (fun b => if y.down then χ' b / χ b else χ b / χ' b) := by
  unfold Smear at e
  cases d : y.down with
  | false =>
    have hstep := color_sepia (hl := hl) (u := u) (c := c) (χ := χ) (χ' := χ') hy
    rw [d] at hstep
    rw [d] at e
    exact hstep s t (fun z => e z)
  | true =>
    have hstep := color_sepia (hl := hl) (u := u) (c := c) (χ := χ') (χ' := χ) hy
    rw [d] at hstep
    rw [d] at e
    exact hstep t s (fun z => e z)

lemma Smear.map {R T} {z s t d}
    (e : Smear p k σ h h' hl z s t d) (φ : R ⟶ T)
    {z'} (g : (uGear ..).map φ z = z') :
    Smear p k σ h h' hl z' ((page p k σ h h' hl false).val.map φ g s)
      ((page p k σ h h' hl true).val.map φ g t) (φ.hom d) := by
  unfold Smear at *
  split <;> rename_i hy
  · rw [ite_eq_left hy] at e
    exact ((dab p k σ h h' hl true).hom.naturality φ g t).trans
      ((congrArg _ e).trans (QC.map_smul' ..))
  · rw [ite_eq_right hy] at e
    exact ((dab p k σ h h' hl false).hom.naturality φ g s).trans
      ((congrArg _ e).trans (QC.map_smul' ..))

end OAI.NumberTheory.Langlands.LatticeModifications.uGear
