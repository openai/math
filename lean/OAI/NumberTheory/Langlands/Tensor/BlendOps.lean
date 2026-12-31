module

public import OAI.NumberTheory.Langlands.Tensor.Blend
public import OAI.NumberTheory.Langlands.Tensor.BasicOps
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Making straight chords -/

public section
namespace OAI.NumberTheory.Langlands.Tensor

variable {X Y A B C : Type}

theorem SFormat.map_prod (s : SFormat X A) (t : SFormat X B) (φ : X → Y) :
    (s.prod t).map φ = (s.map φ).prod (t.map φ) := by
  refine ext (fun _ _ _ => ?_) (fun _ => rfl)
  simp only [map_fmt, prod_fmt, Format.map_eqAt, Format.prod_eqAt, forall_and]

theorem SFormat.map_id (s : SFormat X A) : s.map id = s := by
  refine ext (fun _ _ _ => ?_) (fun _ => rfl)
  simp

namespace Sheet.Blend

variable [AddCommMonoid X] [Module ℝ X] {a b : ℝ} {x y z : Sheet X A}

/-- Always possible to represent a blend with legs indexed by `X × X`. -/
@[elab_as_elim] theorem inductionOn {motive : Sheet X A → Sheet X A → Sheet X A → Prop}
    (h : Blend a b x y z)
    (mk : ∀ {α} [Countable α] (s t : SFormat (X × X) α) (h : s.fmt = t.fmt) (v : α → A),
      motive (Sheet.mk (s.map Prod.fst) v) (Sheet.mk (t.map Prod.snd) v)
        (Sheet.mk ((s.mix t h a b).map fun p => a • p.1 + b • p.2) v)) :
    motive x y z := by
  cases h with
  | mk s t h f g v =>
    let e := fun j => (f j, g j)
    have he : (s.map e).fmt = (t.map e).fmt := congrArg (Format.map · e) h
    have k := mk _ _ he v
    have mix : (s.map e).mix (t.map e) he a b = (s.mix t h a b).map e := rfl
    rw [mix, SFormat.map_map, SFormat.map_map, SFormat.map_map] at k
    exact k

theorem zipWith (h : Blend a b x y z) {x' y' z' : Sheet X B}
    (k : Blend a b x' y' z') (f : A → B → C) :
    Blend a b (x.zipWith x' f) (y.zipWith y' f) (z.zipWith z' f) := by
  refine inductionOn h ?_
  intro α _ s t he v
  refine inductionOn k ?_
  intro β _ s' t' he' v'
  simp only [zipWith_mk, ← SFormat.map_prod]
  have hp : (s.prod s').fmt = (t.prod t').fmt := congrArg₂ Format.prod he he'
  have hm : (s.mix t he a b).prod (s'.mix t' he' a b) = (s.prod s').mix (t.prod t') hp a b := by
    refine SFormat.ext (fun _ _ _ => Iff.rfl) (fun i => ?_)
    simp only [SFormat.mix_score, SFormat.prod_score, mul_add]
    exact add_add_add_comm ..
  rw [hm]
  exact mk ..

theorem mul [Mul A] (h : Blend a b x y z) {x' y' z' : Sheet X A}
    (k : Blend a b x' y' z') :
    Blend a b (x * x') (y * y') (z * z') :=
  h.zipWith k _

theorem map (h : Blend a b x y z) (f : A → B) :
    Blend a b (x.map f) (y.map f) (z.map f) := by
  cases h
  simp only [map_mk]
  exact mk ..

theorem place [AddCommMonoid Y] [Module ℝ Y] (h : Blend a b x y z)
    (f g k : X → Y) (hk : ∀ u v, k (a • u + b • v) = a • f u + b • g v) :
    Blend a b (x.place f) (y.place g) (z.place k) := by
  cases h
  simp only [place_mk, SFormat.map_map, hk]
  exact mk ..

set_option backward.isDefEq.respectTransparency.types false in
theorem shift (h : Blend a b x y z) (c d : ℝ) :
    Blend a b (x.shift c) (y.shift d) (z.shift (a * c + b * d)) := by
  cases h with
  | mk s t h f g v =>
    have h' : (s.mix t h a b).shift (a * c + b * d) =
        (s.shift c).mix (t.shift d) h a b := by
      refine SFormat.ext (fun _ _ _ => Iff.rfl) (fun i => ?_)
      simp only [SFormat.mix_score, SFormat.shift_score, mul_add]
      exact add_add_add_comm ..
    have k := mk (a := a) (b := b) (s.shift c) (t.shift d) h f g v
    rw [← h'] at k
    simp only [shift_mk]
    exact k

set_option backward.isDefEq.respectTransparency.types false in
theorem scale (h : Blend a b x y z) (c : ℝ) :
    Blend a b (x.scale c) (y.scale c) (z.scale c) := by
  cases h with
  | mk s t h f g v =>
    have h' : (s.mix t h a b).scale c =
        (s.scale c).mix (t.scale c) h a b := by
      refine SFormat.ext (fun _ _ _ => Iff.rfl) (fun i => ?_)
      simp only [SFormat.mix_score, SFormat.scale_score]
      rw [mul_add, mul_left_comm c a, mul_left_comm c b]
    have k := mk (a := a) (b := b) (s.scale c) (t.scale c) h f g v
    rw [← h'] at k
    simp only [scale_mk]
    exact k

set_option backward.isDefEq.respectTransparency.types false in
theorem place_scale (w : Sheet Y A) (f g : Y → X) (c d : ℝ) :
    Blend a b ((w.place f).scale c) ((w.place g).scale d)
      ((w.place fun i => a • f i + b • g i).scale (a * c + b * d)) := by
  induction w using Sheet.inductionOn with
  | mk s v =>
    have h' : s.scale (a * c + b * d) =
        (s.scale c).mix (s.scale d) rfl a b := by
      refine SFormat.ext (fun _ _ _ => Iff.rfl) (fun i => ?_)
      simp only [SFormat.mix_score, SFormat.scale_score, add_mul, mul_assoc]
    have k := mk (a := a) (b := b) (s.scale c) (s.scale d) rfl f g v
    rw [← h'] at k
    simp only [place_mk, scale_mk]
    exact k

theorem of_place (hab : a + b = 1) (w : Sheet Y A) (f g : Y → X) :
    Blend a b (w.place f) (w.place g) (w.place fun i => a • f i + b • g i) := by
  simpa only [mul_one, hab, scale_one] using place_scale (a := a) (b := b) w f g 1 1

theorem refl (hab : a + b = 1) (x : Sheet X A) : Blend a b x x x := by
  have e : (fun i : X => a • id i + b • id i) = id :=
    funext fun _ => by rw [← add_smul, hab, one_smul]
  simpa only [e, place_id] using of_place hab x id id

theorem singleton (u : A) :
    Blend a b (Sheet.singleton (X := X) u) (Sheet.singleton u) (Sheet.singleton u) := by
  simpa only [place_singleton, scale_singleton] using
    place_scale (a := a) (b := b) (Sheet.singleton (X := X) u) id id 0 0

theorem one [One A] : Blend a b (1 : Sheet X A) 1 1 :=
  singleton _

theorem single {α} [Countable α] (u v : X) (σ ψ : α → ℝ) (w : α → A) :
    Blend a b (Sheet.mk (.single u σ) w) (Sheet.mk (.single v ψ) w)
      (Sheet.mk (.single (a • u + b • v) fun i => a * σ i + b * ψ i) w) := by
  have k := mk (a := a) (b := b) (.single () σ) (.single () ψ)
    rfl (fun _ => u) (fun _ => v) w
  have e (u : X) (σ : α → ℝ) :
      (SFormat.single () σ).map (fun _ => u) = .single u σ := by
    refine SFormat.ext (fun z i j => ?_) (fun _ => rfl)
    simp [eq_comm]
  rw [← e, ← e, ← e]
  exact k

theorem prod {ι : Type*} [CommMonoid A] {s : Finset ι} {x y z : ι → Sheet X A}
    (h : ∀ i ∈ s, Blend a b (x i) (y i) (z i)) :
    Blend a b (∏ i ∈ s, x i) (∏ i ∈ s, y i) (∏ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact one
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j
      (Finset.mem_insert_of_mem hj)))

theorem list_prod {ι : Type*} [Monoid A] {l : List ι} {x y z : ι → Sheet X A}
    (h : ∀ i ∈ l, Blend a b (x i) (y i) (z i)) :
    Blend a b (l.map x).prod (l.map y).prod (l.map z).prod := by
  induction l with
  | nil => exact one
  | cons i l ih => exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

end Sheet.Blend
end OAI.NumberTheory.Langlands.Tensor
