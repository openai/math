module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Spark

/-!
# Smoke: evaluating pressure loss in generic cuts

We measure the directed gap to a generic target, even if there's
no rank bound on the target. Then we read smoke of joint pressure
in terms of cartesian arrays sold from the unary pose sets.


-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}
open Filter _root_.Topology
open scoped Ac
variable {U : UFrame I} {v : Viewport U}
variable [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}]

namespace Aerial

variable (X : Aerial C) (v : Viewport U) (t : X.Tops)

abbrev full := X.sub v (fun i => genRed (v.W i) (t i))

def smoke (a : X.Pic v) :=
  ((elen _).eGap a.val (X.full v t)).toReal

private lemma finite (a : X.Pic v) : (elen _).eGap a.val (X.full v t) < ⊤ := by
  refine lt_of_le_of_lt ?_ a.2
  rw [← (elen _).eGap_add_sb a.val (X.full v t)]
  exact le_self_add

lemma tendsto_smoke {x : X.Frames v} {a} (h : (X.sound v).Shows x a) :
    Tendsto (fun i => gap (x i) (genRed (v.W i) (t i)) / (X.sound v).scale i)
      U.f (𝓝 (X.smoke v t a)) := by
  refine Sound.recover (fun i =>
    div_nonneg (gap_nonneg ..) ((X.sound v).scale_pos i).le) ?_ ((finite _ _ _ _).ne)
  rw [← h.val]
  exact (X.sound v).tendsto_eGap x _

lemma smoke_mono : Monotone (X.smoke v t) :=
  fun _ _ h => ENNReal.toReal_mono ((finite _ _ _ _).ne) ((elen _).eGap_mono_left h _)

lemma smoke_gap (a b : X.Pic v) :
    X.smoke v t a ≤ gap a b + X.smoke v t b := by
  unfold smoke
  rw [Snapshot.gap_val, ← ENNReal.toReal_add (a.eGap_lt b).ne ((finite _ _ _ _).ne)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(a.eGap_lt b).ne,(finite _ _ _ _).ne⟩)
    ((elen _).eGap_triangle ..)

lemma smoke_sup (a b : X.Pic v) :
    X.smoke v t (a ⊔ b) ≤ X.smoke v t a + X.smoke v t b := by
  unfold smoke
  rw [← ENNReal.toReal_add (finite ..).ne (finite ..).ne]
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(finite ..).ne,(finite ..).ne⟩)
  refine ((elen _).eGap_triangle _ (X.full v t ⊔ b.val) _).trans
    (add_le_add ((elen _).eGap_sup ..) ?_)
  rw [sup_comm, (elen _).eGap_sup_left _ le_rfl]

set_option backward.isDefEq.respectTransparency.types false in
lemma smoke_many {ι : Type*} (F : ι → X.Pic v) (s : Finset ι) :
    X.smoke v t (s.sup F) ≤ ∑ i ∈ s, X.smoke v t (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty,Finset.sum_empty,smoke]
    rw [(elen _).eGap_of_le (show (⊥ : X.Pic v).val ≤ _ from bot_le), ENNReal.toReal_zero]
  | @insert i s h ih =>
    rw [Finset.sup_insert,Finset.sum_insert h]
    exact (X.smoke_sup ..).trans (add_le_add le_rfl ih)

lemma smoke_tube {Y : X.Tops} {r} (hr : (X.sound v).Rate Y r) (h : ℝ) :
    Tendsto (fun i => gap (genRed (v.width i * h) (Y i)) (genRed _ (t i)) /
      (X.sound v).scale i) U.f (𝓝 (X.smoke v t ((X.sound v).tube v.W Y h))) := by
  apply (X.tendsto_smoke v t (hr.shows _ _)).congr'
  filter_upwards [v.wide h] with i hi
  change gap (genTail _ (v.width i * h) _) _ / _ = _
  rw [genTail_of_le hi, Mor.gap_gc,genRed_up]

variable [∀ i, LocalCore (C i)]
variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]

abbrev rawProduct (Y : Aerial C) : Aerial C where
  bundle i := X.bundle i ⊗ₒ Y.bundle i
  unit i := X.unit i * Y.unit i
  unit_pos i := mul_pos (X.unit_pos i) (Y.unit_pos i)

def rawPair (Y : Aerial C) : Pairing X Y (X.rawProduct Y) where
  iso _ := IsoA.refl _
  unit _ := rfl

omit [Serre.Available] in
lemma rawPair_top (Y : Aerial C) (x : X.Tops) (y : Y.Tops) :
    (X.rawPair Y).top x y = fun i => (x i).tensor (y i) := by
  funext i
  change ((gen _).map (aid _)).push _ = _
  simp

end Aerial

namespace Capsule

variable {X Y : I → Type} (x : Capsule C X) (y : Capsule C Y)
variable [∀ i, LocalCore (C i)]
variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
   [∀ i, Subsingleton (Eval (C i))]
local notation "Z" => x.aerial.rawProduct y.aerial
local notation "e" => x.aerial.rawPair y.aerial

def plate {i : I} (W : ℝ) (L : Finset (X i)) :
    Sb (win W (x.bundle i)) :=
  L.sup fun p => genRed W (x.cut i p)

def plateGap (t : (Z).Tops) {i : I} (W : ℝ) (L : Finset (X i)) (M : Finset (Y i)) :=
  gap ((x.plate W L).tensor (y.plate W M)) (genRed W (t i))

omit [GenericKit] [Serre.Available] in
private lemma push_sup' {D : Ac} [Abel D] {A B : D} (f : Mor A B)
    {ι : Type} (s : Finset ι) (g : ι → Sb A) :
    f.push (s.sup g) = s.sup (fun p => f.push (g p)) := by
  classical
  induction s using Finset.induction_on <;> simp_all [Mor.push_sup]

variable {x y} {h : ℝ} {L : ∀ i, Finset (X i)} {M : ∀ i, Finset (Y i)}

set_option backward.isDefEq.respectTransparency.types false in
omit [Serre.Available] [∀ i, Subsingleton (Eval (C i))] in
private lemma facet_plates (hh : 0 ≤ h) (i : I) (hw : v.width i * h ≤ v.W i) :
    (e).raw v h (x.trays v L h) (y.trays v M h) i =
      (up _ hw).push ((x.plate _ (L i)).tensor (y.plate _ (M i))) := by
  let w := v.width i * h
  have h0 : 0 ≤ w := mul_nonneg (v.width_pos i).le hh
  have fact (W : ℝ) (hW : w ≤ W) := facet_finSup_genTail h0 hW
    (r := fun _ => w) (s := fun _ => w)
    (a := L i) (b := M i)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (x.cut i) (y.cut i)
  simp only [add_sub_cancel_right] at fact
  have small := fact w le_rfl
  rw [facet_width h0] at small
  simp only [genTail_self] at small
  change ((win _).map (aid _)).push _ = _
  rw [(win _).map_aid, Mor.aid_push]
  refine (fact _ hw).trans ?_
  unfold plate
  rw [small]
  symm
  refine (push_sup' _ _ _).trans (Finset.sup_congr rfl fun _ _ => ?_)
  refine (push_sup' _ _ _).trans (Finset.sup_congr rfl fun _ _ => ?_)
  exact (genTail_of_le hw _).symm

lemma smoke_cross (t : (Z).Tops) (hx : x.Valid U) (hy : y.Valid U) (hh : 0 ≤ h)
    {S T a b} (qa : x.Quote v S h a L) (qb : y.Quote v T h b M) :
    Tendsto (fun i => x.plateGap y t (v.width i * h) (L i) (M i) / ((Z).sound v).scale i)
      U.f (𝓝 ((Z).smoke v t ((e).cross v h a b))) := by
  obtain ⟨_,rx⟩ := qa.toListOK.rated hx v hh
  obtain ⟨_,ry⟩ := qb.toListOK.rated hy v hh
  apply ((Z).tendsto_smoke v t ((e).shows_raw rx ry qa.shows qb.shows)).congr'
  filter_upwards [v.wide h] with i hi
  erw [facet_plates hh i hi,Mor.gap_gc,genRed_up]; rfl

end Capsule

namespace Anchor.Coal

variable {X Y : I → Type} {x : Capsule C X} {y : Capsule C Y}
variable [∀ i, LocalCore (C i)]
variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
   [∀ i, Subsingleton (Eval (C i))]

variable {a : ℝ} (m : Coal U x a) (n : Coal U y a) (f : Fire v a)
local notation "Z" => x.aerial.rawProduct y.aerial
local notation "e" => x.aerial.rawPair y.aerial
variable (t : (x.aerial.rawProduct y.aerial).Tops)

def soot := (Z).smoke v t (m.spark n f e)

variable [U.CI]

lemma eventually_plate {L M}
    (hL : x.ListOK U (m.field f) L) (hM : y.ListOK U (n.field f) M)
    {η} (h : m.soot n f t < η) :
    ∀ᶠ i in U.f, x.plateGap y t (v.width i * f.heat) (L i) (M i) / ((Z).sound v).scale i < η := by
  obtain ⟨_,rx⟩ := hL.rated m.issues.valid v f.hot.le
  obtain ⟨_,ry⟩ := hM.rated n.issues.valid v f.hot.le
  have qx : x.Quote v _ _ _ _ := ⟨hL,rx.shows_capture⟩
  have qy : y.Quote v _ _ _ _ := ⟨hM,ry.shows_capture⟩
  have c := (e).mono (m.film f) (n.film f)
    (qx.le (m.sold f).covers) (qy.le (n.sold f).covers)
  exact (Capsule.smoke_cross t m.issues.valid n.issues.valid f.hot.le qx qy).eventually
    (gt_mem_nhds (lt_of_le_of_lt ((Z).smoke_mono v t c) h))

lemma soot_le {η}
    (h : ∀ {L M}, x.ListOK U (m.field f) L → y.ListOK U (n.field f) M →
      ∀ᶠ i in U.f, x.plateGap y t (v.width i * f.heat) (L i) (M i) /
        ((Z).sound v).scale i ≤ η) :
    m.soot n f t ≤ η := by
  obtain ⟨r,rx⟩ := m.film f
  obtain ⟨s,ry⟩ := n.film f
  have hr := rx.nonneg
  have hs := ry.nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (r+s+1)
  have pos : 0 < r+s+1 := by positivity
  have hd : 0 < δ := div_pos hε pos
  obtain ⟨_,u,qx,gx⟩ := (m.sold f).approx hd
  obtain ⟨_,w,qy,gy⟩ := (n.sold f).approx hd
  have k := le_of_tendsto
    (Capsule.smoke_cross t m.issues.valid n.issues.valid f.hot.le qx qy)
    (h qx.toListOK qy.toListOK)
  rw [add_comm η]
  refine ((Z).smoke_gap v t _ ((e).cross _ _ u w)).trans (add_le_add ?_ k)
  have uf := rx.film.sub (qx.le (m.sold f).covers)
  have wf := ry.film.sub (qy.le (n.sold f).covers)
  refine ((e).gap_bound rx ry uf wf).trans ?_
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right gx.le hs)
    (mul_le_mul_of_nonneg_left gy.le hr)) ?_
  linarith only [hd, show δ * (r+s+1) = ε from div_mul_cancel₀ _ pos.ne']

end Anchor.Coal
end OAI.NumberTheory.Langlands.LatticeModifications
