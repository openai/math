module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Spaces

/-!
# Detecting up to average

For an invariant map f, a convenient test that f induces an isomorphism
on invariants: surjectivity plus average killing kernel.
Use also with probes. Explicit rational average for compatibility with
K-theory telescope.
-/

@[expose] public section
noncomputable section
open Function CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK

variable {G : Type*} [Fintype G]

section

variable {A B A' B' : Type*} [AddCommGroup A] [AddCommGroup B]
variable [AddCommGroup A'] [AddCommGroup B']
variable [Module ℚ A] [Module ℚ A']

def avg (u : G → A →+ A) : A →+ A :=
  (Fintype.card G : ℚ)⁻¹ • ∑ g, u g

lemma avg_apply (u : G → A →+ A) (x) :
    avg u x = (Fintype.card G : ℚ)⁻¹ • ∑ g, u g x := by
  rw [avg, AddMonoidHom.smul_apply, AddMonoidHom.finsetSum_apply]

lemma avg_map (u : G → A →+ A) (v : G → A' →+ A') (f : A →+ A')
    (h : ∀ g x, f (u g x) = v g (f x)) (x) :
    f (avg u x) = avg v (f x) := by
  rw [avg_apply, map_rat_smul, map_sum, avg_apply]
  simp_rw [h]

lemma avg_invariant [Nonempty G] (u : G → A →+ A) (f : A →+ A')
    (h : ∀ g x, f (u g x) = f x) (x) : f (avg u x) = f x := by
  rw [avg_apply, map_rat_smul, map_sum]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ,
    inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero)]

lemma avg_right [Group G] (u : G → A →+ A)
    (h : ∀ g g', u (g*g') = (u g).comp (u g')) (g) (x) :
    avg u (u g x) = avg u x := by
  rw [avg_apply, avg_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _
    (fun t => DFunLike.congr_fun (h t g).symm x)

lemma avg_idem [Group G] (u : G → A →+ A)
    (h : ∀ g g', u (g*g') = (u g).comp (u g')) (x) :
    avg u (avg u x) = avg u x :=
  avg_invariant _ _ (avg_right _ h) _

/-- Surjective; kernel killed by the average. -/
structure Detects (f : A →+ B) (u : G → A →+ A) : Prop where
  surj : Surjective f
  kill {x} : f x = 0 → avg u x = 0

namespace Detects
variable {f : A →+ B} {u : G → A →+ A}
variable {f' : A' →+ B'} {u' : G → A' →+ A'}

lemma of_bijective (h : Bijective f) (u : G → A →+ A) : Detects f u :=
  ⟨h.surjective, fun hx => by rw [h.injective (hx.trans (map_zero f).symm), map_zero]⟩

lemma congr (a : A →+ A') (b : B →+ B') (ha : Bijective a) (hb : Bijective b)
    (w : ∀ x, b (f x) = f' (a x)) (v : ∀ g x, a (u g x) = u' g (a x)) :
    Detects f u ↔ Detects f' u' := by
  constructor
  · intro h
    constructor
    · intro y
      obtain ⟨y, rfl⟩ := hb.surjective y
      obtain ⟨x, rfl⟩ := h.surj y
      exact ⟨_, (w _).symm⟩
    · intro x hx
      obtain ⟨x, rfl⟩ := ha.surjective x
      have z : f x = 0 := hb.injective (by rw [w, hx, map_zero])
      rw [← avg_map _ _ a v, h.kill z, map_zero]
  · intro h
    constructor
    · intro y
      obtain ⟨x, hx⟩ := h.surj (b y)
      obtain ⟨x, rfl⟩ := ha.surjective x
      exact ⟨_, hb.injective ((w _).trans hx)⟩
    · intro x hx
      apply ha.injective
      rw [map_zero, avg_map _ _ a v]
      exact h.kill (by rw [← w, hx, map_zero])

/-- Average killed, so any invariant map kills too. -/
lemma vanish [Nonempty G] (h : Detects f u)
    (p : A →+ A') (hp : ∀ g x, p (u g x) = p x) {x} (hx : f x = 0) :
    p x = 0 := by
  rw [← avg_invariant u p hp, h.kill hx, map_zero]

end Detects

end

namespace Probe

variable {D : Type*} [Category* D]
variable (F : Probe D) {P Q P' Q' R R' : D ⥤ Cx.{0}}

def Detect (f : P ⟶ Q) (u : G → (P ⟶ P)) : Prop :=
  ∀ i, Detects (F.map f i) (fun g => F.map (u g) i)

lemma detect_of_weq {f : P ⟶ Q} (h : F.Weq f) (u : G → (P ⟶ P)) : F.Detect f u :=
  fun i => .of_bijective (h i) _

lemma detect_congr {f : P ⟶ Q} {u : G → (P ⟶ P)} {f' : P' ⟶ Q'} {u' : G → (P' ⟶ P')}
    (a : P ⟶ P') (b : Q ⟶ Q') (ha : F.Weq a) (hb : F.Weq b)
    (w : f ≫ b = a ≫ f') (v : ∀ g, u g ≫ a = a ≫ u' g) :
    F.Detect f u ↔ F.Detect f' u' :=
  forall_congr' fun i => Detects.congr _ _ (ha i) (hb i)
    (by intro x; rw [← F.map_comp_apply, w, F.map_comp_apply])
    (by intro g x; rw [← F.map_comp_apply, v, F.map_comp_apply])

lemma detect_les [Group G] {f : P ⟶ Q} {k : Q ⟶ R} {f' : P' ⟶ Q'} {k' : Q' ⟶ R'}
    (s : ExactRows f k) (t : ExactRows f' k')
    {a : P ⟶ P'} {b : Q ⟶ Q'} {c : R ⟶ R'}
    {u : G → (P ⟶ P)} {v : G → (Q ⟶ Q)} {w : G → (R ⟶ R)}
    (ha : F.Detect a u) (hc : F.Detect c w)
    (hf : f ≫ b = a ≫ f') (hk : k ≫ c = b ≫ k')
    (hu : ∀ g, f ≫ v g = u g ≫ f) (hw : ∀ g, k ≫ w g = v g ≫ k)
    (hv : ∀ g g', v (g*g') = v g' ≫ v g)
    (hb : ∀ g, v g ≫ b = b) (hwc : ∀ g, w g ≫ c = c) :
    F.Detect b v := by
  intro i
  have D := F.maps s t a b c hf hk
  have E g := F.maps s s _ _ _ (hu g) (hw g)
  constructor
  · intro y
    obtain ⟨z, hz⟩ := (hc i).surj (F.map k' i y)
    have hzδ : F.map a _ (F.δ s rfl z) = 0 := calc
      _ = F.δ t rfl (F.map c _ z) := DFunLike.congr_fun (D.comm_δ _).symm _
      _ = 0 := by rw [hz]; exact ((F.les t).right rfl).apply_apply_eq_zero _
    let z' := avg (fun g => F.map (w g) i) z
    have hd : F.δ s rfl z' = 0 :=
      (avg_map _ (fun g => F.map (u g) _) (F.δ s rfl)
        (fun g => DFunLike.congr_fun ((E g).comm_δ rfl)) z).trans ((ha _).kill hzδ)
    obtain ⟨x, hx⟩ := ((F.les s).right rfl z').mp hd
    have hkx : F.map k' i (y - F.map b i x) = 0 := by
      rw [map_sub, ← F.map_comp_apply, ← hk, F.map_comp_apply, hx, sub_eq_zero, ← hz]
      symm
      exact avg_invariant _ _ (fun g _ => by rw [← F.map_comp_apply, hwc]) z
    obtain ⟨x', hx'⟩ := ((F.les t).mid i _).mp hkx
    obtain ⟨x', rfl⟩ := (ha i).surj x'
    exact ⟨F.map f i x' + x, by
      rw [_root_.map_add, ← F.map_comp_apply, hf, F.map_comp_apply, hx', sub_add_cancel]⟩
  · intro y hy
    let y' := avg (fun g => F.map (v g) i) y
    have hky : F.map c i (F.map k i y) = 0 := by
      rw [← F.map_comp_apply, hk, F.map_comp_apply, hy, map_zero]
    have hd : F.map k i y' = 0 :=
      (avg_map _ (fun g => F.map (w g) _) _
        (fun g => DFunLike.congr_fun ((E g).comm_g i)) y).trans ((hc _).kill hky)
    obtain ⟨x, hx⟩ := ((F.les s).mid i _).mp hd
    have hfx : F.map f' i (F.map a i x) = 0 := by
      rw [← F.map_comp_apply, ← hf, F.map_comp_apply, hx]
      exact (avg_invariant _ _ (fun g _ => by rw [← F.map_comp_apply, hb]) y).trans hy
    let h := sub_add_cancel i 1
    obtain ⟨z, hz⟩ := ((F.les t).left h _).mp hfx
    obtain ⟨z, rfl⟩ := (hc _).surj z
    have hx' : F.map a i (x - F.δ s h z) = 0 := by
      rw [map_sub, sub_eq_zero, ← hz]
      exact DFunLike.congr_fun (D.comm_δ h) _
    replace hx' := congrArg (F.map f i) ((ha i).kill hx')
    rw [map_zero, avg_map _ (fun g => F.map (v g) i) (F.map f i)
      (fun g => DFunLike.congr_fun ((E g).comm_f i)),
      map_sub, ((F.les s).left h).apply_apply_eq_zero, sub_zero, hx] at hx'
    rwa [← avg_idem _ (fun g g' => by rw [hv, F.map_comp])]

lemma detect_shift (f : P ⟶ Q) (u : G → (P ⟶ P)) :
    F.Detect (Cx.shiftF.map f 1) (fun g => Cx.shiftF.map (u g) 1) ↔ F.Detect f u := by
  unfold Detect
  conv_rhs => rw [← (Equiv.addRight (1:ℤ)).forall_congr_right]
  exact forall_congr' fun i => Detects.congr
    (F.susp P rfl).toAddMonoidHom (F.susp Q rfl).toAddMonoidHom
    (F.susp _ _).bijective (F.susp _ _).bijective
    (F.susp_naturality f rfl) (fun g => F.susp_naturality (u g) rfl)

variable {X Y X' Y' : Space D}

open Cx (single shift)

private def raise (X : Space D) (n : ℤ) :
    qfree X n ⟶ Cx.shiftF (qfree X (n+1)) 1 where
  app _ := {
    f i := {
      toFun x := ⟨x.1, fun h => x.2 (by omega)⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
    comm := by
      intro i j h x
      apply shift.ext
      simp [qfree]
      rfl }
  naturality _ _ _ := rfl

private lemma raise_weq (X : Space D) (n) : F.Weq (raise X n) :=
  F.qiso _ fun _ => Cx.Hom.qiso_of_bijective _ fun i =>
    bijective_iff_has_inverse.mpr
      ⟨fun x => ⟨x.1, fun _ => x.2 (by omega)⟩, fun _ => rfl, fun _ => rfl⟩

/-- Detection on motives in every degree. -/
def Tests (f : X ⟶ Y) (u : G → (X ⟶ X)) : Prop :=
  ∀ n i, Detects (F.push f n i) (fun g => F.push (u g) n i)

lemma tests_iff (f : X ⟶ Y) (u : G → (X ⟶ X)) (n) :
    F.Tests f u ↔ F.Detect (qfree.map f n) (fun g => qfree.map (u g) n) := by
  let p (n) := F.Detect (qfree.map f n) (fun g => qfree.map (u g) n)
  have step m : p m ↔ p (m+1) :=
    (F.detect_congr (raise X m) (raise Y m) (F.raise_weq _ _) (F.raise_weq _ _)
      rfl (fun _ => rfl)).trans (F.detect_shift _ _)
  refine ⟨fun h => h n, fun h m => ?_⟩
  change p m
  induction m using Int.inductionOn' (b := n) with
  | zero => exact h
  | succ k _ ih => exact (step k).mp ih
  | pred k _ ih => exact (step _).mpr (by rwa [sub_add_cancel])

lemma tests_bijective (f : X ⟶ Y) (u : G → (X ⟶ X)) (h : ∀ a, Bijective (f.app a)) :
    F.Tests f u := fun n i => .of_bijective (F.push_bijective f h n i) _

lemma tests_congr {f : X ⟶ Y} {u : G → (X ⟶ X)} {f' : X' ⟶ Y'} {u' : G → (X' ⟶ X')}
    (a : X ⟶ X') (b : Y ⟶ Y')
    (ha : ∀ n i, Bijective (F.push a n i)) (hb : ∀ n i, Bijective (F.push b n i))
    (w : f ≫ b = a ≫ f') (v : ∀ g, u g ≫ a = a ≫ u' g) :
    F.Tests f u ↔ F.Tests f' u' :=
  forall_congr' fun n => forall_congr' fun i => Detects.congr _ _ (ha n i) (hb n i)
    (fun _ => by rw [F.push_push, w, F.push_push])
    (fun _ _ => by rw [F.push_push, v, F.push_push])

end Probe
end OAI.NumberTheory.Transcendence.MixedTate.DAK
