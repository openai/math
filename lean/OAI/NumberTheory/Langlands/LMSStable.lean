module

public import OAI.NumberTheory.Langlands.LMS.StableDefs
public import OAI.NumberTheory.Langlands.LMS.Basic
public import OAI.NumberTheory.Langlands.LMS.ShearLe

/-!
# Arrow calculus in a local metric system

We derive the formal linear category rules directly from the stability (shear)
definition. No scalar bound is needed.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands

open scoped Ac
variable {C : Ac} [Tensor C] [Rows C] {A B D E : Row C}

namespace Row.Iso

theorem shear_zero (h : A.Same B) : shear h 0 = refl _ :=
  ext_iso (bip.shear_zero ..)

theorem shear_add (h : A.Same B) (f g : Mor A.obj B.obj) :
    shear h (f + g) = (shear h f).trans (shear h g) :=
  ext_iso (bip.shear_add ..)

theorem shear_neg (h : A.Same B) (f : Mor A.obj B.obj) :
    shear h (-f) = (shear h f).symm :=
  ext_iso (bip.shear_neg ..)

theorem shear_trans_sum (h : A.Same B) (e : A.Iso D) (i : B.Iso E)
    {f : Mor A.obj B.obj} {g : Mor D.obj E.obj} (w : f ≫ₐ i.hom = e.hom ≫ₐ g) :
    (shear h f).trans (e.sum i h) =
    (e.sum i h).trans (shear (h.via e i) g) := by
  apply ext
  simp [shear, sum, bip.iso]
  apply bip.ext_in <;> simp [bip.shear_hom_snd_seq, Mor.seq_add, w]

theorem shear_inl (h : A.Same B) (k : B.Same D) (f : Mor A.obj B.obj) :
    ((shear h f).sum (refl D) (h.sumLeft k)).trans (sumAssoc h k) =
    (sumAssoc h k).trans (shear (h.sumRight k) (f ≫ₐ bip.inl)) := by
  apply ext
  simp [shear, sum, bip.iso, sumAssoc, bip.assoc]
  apply bip.ext_in
  · simp
  apply bip.ext_in <;> simp [Mor.add_seq, Mor.seq_add]

theorem shear_snd (h : A.Same B) (k : B.Same D) (g : Mor B.obj D.obj) :
    (shear (h.sumLeft k) (bip.snd ≫ₐ g)).trans (sumAssoc h k) =
    (sumAssoc h k).trans ((refl A).sum (shear k g) (h.sumRight k)) := by
  apply ext
  simp [shear, sum, bip.iso, sumAssoc, bip.assoc]
  apply bip.ext_in
  · simp
  apply bip.ext_in <;> simp [Mor.seq_add]

end Row.Iso

namespace LMS

variable {t : Bool} (S : LMS C t) (h : A.Same B) (k : B.Same D) (x : S A) (y : S B) (z : S D)
variable (f : Mor A.obj B.obj) (g : Mor B.obj D.obj)

@[simp] theorem stable_aid (x y : S A) :
    S.Stable .rfl x (aid _) y ↔ x ≤ y :=
  S.shear_sum_eq_iff x y

@[simp] theorem stable_zero : S.Stable h x 0 y := by
  rw [Stable, Row.Iso.shear_zero, act_refl]

variable {S h x y f}

theorem Stable.eqn (hf : S.Stable h x f y) :
    S.act (.shear h f) (S.sum h x y) = S.sum h x y := hf

theorem Stable.add (hf : S.Stable h x f y) {f'} (hf' : S.Stable h x f' y) :
    S.Stable h x (f + f') y := by
  rw [Stable, Row.Iso.shear_add, act_trans, hf.eqn, hf'.eqn]

theorem Stable.neg (hf : S.Stable h x f y) : S.Stable h x (-f) y := by
  rw [Stable, Row.Iso.shear_neg]
  apply S.act_injective (.shear h f)
  rw [act_act_symm, hf.eqn]

theorem Stable.sub (hf : S.Stable h x f y) {f'} (hf' : S.Stable h x f' y) :
    S.Stable h x (f - f') y := by
  rw [sub_eq_add_neg]
  exact hf.add hf'.neg

variable (S h x y)

theorem fix_iff (u : A.Iso A) (v : B.Iso B) (e : A.Iso B)
    (w : u.trans e = e.trans v) :
    S.act u x = x ↔ S.act v (S.act e x) = S.act e x := by
  rw [← act_trans, ← w, act_trans, act_inj]

theorem stable_act_iff (e : A.Iso D) (i : B.Iso E)
    {g : Mor D.obj E.obj} (w : f ≫ₐ i.hom = e.hom ≫ₐ g) :
    S.Stable (h.via e i) (S.act e x) g (S.act i y) ↔ S.Stable h x f y := by
  unfold Stable
  rw [S.fix_iff _ _ _ _ (Row.Iso.shear_trans_sum h e i w), act_sum]

variable (f)

theorem stable_seq_inl :
    S.Stable (h.sumRight k) x (f ≫ₐ bip.inl) (S.sum k y z) ↔ S.Stable h x f y := by
  unfold Stable
  rw [← act_sumAssoc,
    ← S.fix_iff _ _ _ _ (Row.Iso.shear_inl h k f), act_sum, act_refl, sum_inj]
  exact and_iff_left rfl

theorem stable_snd_seq :
    S.Stable (h.sumLeft k) (S.sum h x y) (bip.snd ≫ₐ g) z ↔ S.Stable k y g z := by
  unfold Stable
  rw [S.fix_iff _ _ _ _ (Row.Iso.shear_snd h k g), act_sumAssoc, act_sum, act_refl, sum_inj]
  exact and_iff_right rfl

theorem stable_post_iso (i : B.Iso D) :
    S.Stable (h.trans i.same) x (f ≫ₐ i.hom) (S.act i y) ↔ S.Stable h x f y := by
  rw [← S.stable_act_iff h x y (.refl A) i (g := f ≫ₐ i.hom) (by simp), act_refl]

theorem stable_seq_inr (l : A.Same D) (u : Mor A.obj D.obj) :
    S.Stable (l.trans k.right) x (u ≫ₐ bip.inr) (S.sum k y z) ↔ S.Stable l x u z := by
  rw [← S.stable_post_iso _ _ _ _ (.sumComm k), act_sumComm,
    ← S.stable_seq_inl l k.symm x z y]
  rw [Mor.seq_assoc, show bip.inr ≫ₐ (Row.Iso.sumComm k).hom = bip.inl by
    apply bip.ext_in <;> simp [Row.Iso.sumComm, bip.swap]]

theorem stable_iso (e : A.Iso B) :
    S.Stable e.same x e.hom y ↔ S.act e x ≤ y := by
  rw [← S.stable_act_iff _ _ _ e (.refl B) (g := aid _) (by simp), act_refl, stable_aid]

theorem stable_act (e : A.Iso B) : S.Stable e.same x e.hom (S.act e x) :=
  (S.stable_iso ..).mpr le_rfl

theorem stable_act_inv (e : A.Iso B) : S.Stable e.same.symm (S.act e x) e.inv x :=
  (S.stable_iso _ _ e.symm).mpr (S.act_symm_act ..).le

variable {S h k x y z f g}

/-- Composition by elementary operations. The shear of g fixes y⊕z, so
both the column (f,0) and its shear (f,gf) are stable; take the difference. -/
theorem Stable.seq (hf : S.Stable h x f y) (hg : S.Stable k y g z) :
    S.Stable (h.trans k) x (f ≫ₐ g) z := by
  have col := (S.stable_seq_inl h k x y z f).mpr hf
  have col' := (S.stable_post_iso _ _ _ _ (.shear k g)).mpr col
  rw [hg.eqn] at col'
  apply (S.stable_seq_inr k x y z (h.trans k) (f ≫ₐ g)).mp
  simpa [Row.Iso.shear, Mor.seq_add] using col'.sub col

theorem Stable.mono_left (hf : S.Stable h x f y) {x'} (hx : x' ≤ x) :
    S.Stable h x' f y := by
  simpa using ((S.stable_aid ..).mpr hx).seq hf

theorem Stable.mono_right (hf : S.Stable h x f y) {y'} (hy : y ≤ y') :
    S.Stable h x f y' := by
  simpa using hf.seq ((S.stable_aid ..).mpr hy)

theorem Stable.mono (hf : S.Stable h x f y) {x' y'} (hx : x' ≤ x) (hy : y ≤ y') :
    S.Stable h x' f y' := (hf.mono_left hx).mono_right hy

variable (S h x y)

theorem stable_inl : S.Stable h.left x bip.inl (S.sum h x y) := by
  simpa using (S.stable_seq_inl .rfl h x x y (aid _)).mpr (by simp)

theorem stable_inr : S.Stable h.right y bip.inr (S.sum h x y) := by
  simpa using (S.stable_seq_inr h y x y .rfl (aid _)).mpr (by simp)

theorem stable_snd : S.Stable h.right.symm (S.sum h x y) bip.snd y := by
  simpa using (S.stable_snd_seq h .rfl x y y (aid _)).mpr (by simp)

theorem stable_fst : S.Stable h.left.symm (S.sum h x y) bip.fst x := by
  have hw := S.stable_act (S.sum h x y) (.sumComm h)
  rw [act_sumComm] at hw
  simpa [Row.Iso.sumComm, bip.swap] using hw.seq (S.stable_snd ..)

theorem stable_aid_refl : S.Stable .rfl x (aid _) x := (S.stable_aid ..).mpr le_rfl

theorem stable_zero_zero (f : Mor A.obj B.obj) : S.Stable h 0 f 0 := by simp [Stable]

variable {x y}

theorem stable_from_sum (l : h.sum.Same D) {p : Mor h.sum.obj D.obj} :
    S.Stable l (S.sum h x y) p z ↔
    S.Stable (h.left.trans l) x (bip.inl ≫ₐ p) z ∧ S.Stable (h.right.trans l) y (bip.inr ≫ₐ p) z := by
  refine ⟨fun hw => ⟨(S.stable_inl ..).seq hw, (S.stable_inr ..).seq hw⟩, ?_⟩
  rintro ⟨hx, hy⟩
  have hw := ((S.stable_fst h x y).seq hx).add ((S.stable_snd h x y).seq hy)
  erw [← Mor.seq_assoc, ← Mor.seq_assoc, ← Mor.add_seq, bip.total, Mor.aid_seq] at hw
  exact hw

theorem stable_to_sum (l : D.Same h.sum) {p : Mor D.obj h.sum.obj} :
    S.Stable l z p (S.sum h x y) ↔
    S.Stable (l.trans h.left.symm) z (p ≫ₐ bip.fst) x ∧
      S.Stable (l.trans h.right.symm) z (p ≫ₐ bip.snd) y := by
  refine ⟨fun hw => ⟨hw.seq (S.stable_fst ..), hw.seq (S.stable_snd ..)⟩, ?_⟩
  rintro ⟨hx, hy⟩
  have hw := (hx.seq (S.stable_inl h x y)).add (hy.seq (S.stable_inr h x y))
  erw [Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_add, bip.total, Mor.seq_aid] at hw
  exact hw

theorem le_sum {w} :
    w ≤ S.sum h x y ↔
    S.Stable h.left.symm w bip.fst x ∧ S.Stable h.right.symm w bip.snd y := by
  rw [← stable_aid, stable_to_sum]
  simp

theorem sum_le {w} :
    S.sum h x y ≤ w ↔
    S.Stable h.left x bip.inl w ∧ S.Stable h.right y bip.inr w := by
  rw [← stable_aid, stable_from_sum]
  erw [Mor.seq_aid, Mor.seq_aid]

variable {S h}

theorem Stable.sup (hf : S.Stable h x f y) {x' y'} (hf' : S.Stable h x' f y') :
    S.Stable h (x ⊔ x') f (y ⊔ y') := by
  rw [Stable, sum_sup, act_sup, hf.eqn, hf'.eqn]

theorem Stable.inf (hf : S.Stable h x f y) {x' y'} (hf' : S.Stable h x' f y') :
    S.Stable h (x ⊓ x') f (y ⊓ y') := by
  rw [Stable, sum_inf, act_inf, hf.eqn, hf'.eqn]

theorem Stable.shift (hf : S.Stable h x f y) (t : ℝ) :
    S.Stable h (shift x t) f (shift y t) := by
  rw [Stable, sum_shift, act_shift, hf.eqn]

@[simp] theorem stable_sup_left {x'} :
    S.Stable h (x ⊔ x') f y ↔ S.Stable h x f y ∧ S.Stable h x' f y := by
  refine ⟨fun hh => ⟨hh.mono_left le_sup_left, hh.mono_left le_sup_right⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  simpa using h₁.sup h₂

@[simp] theorem stable_inf_right {y'} :
    S.Stable h x f (y ⊓ y') ↔ S.Stable h x f y ∧ S.Stable h x f y' := by
  refine ⟨fun hh => ⟨hh.mono_right inf_le_left, hh.mono_right inf_le_right⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  simpa using h₁.inf h₂

theorem isClosed_stable (S : LMS C t) (h : A.Same B) (f : Mor A.obj B.obj) :
    IsClosed {p : S A × S B | S.Stable h p.1 f p.2} :=
  isClosed_eq ((S.continuous_act _).comp (S.continuous_sum h)) (S.continuous_sum h)

open Filter Topology in
theorem stable_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → S A} {v : ι → S B} (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y))
    (H : ∀ᶠ i in l, S.Stable h (u i) f (v i)) :
    S.Stable h x f y :=
  (S.isClosed_stable h f).mem_of_tendsto (hu.prodMk_nhds hv) H

section Shear

/-! A shear realizes binary join/meet. -/

variable (S)

theorem shear_sum_le {x' y'} :
    S.act (.shear h f) (S.sum h x y) ≤ S.sum h x' y' ↔
    x ≤ x' ∧ y ≤ y' ∧ S.Stable h x f y' := by
  rw [← stable_iso, stable_to_sum, stable_from_sum, stable_from_sum]
  simp [Row.Iso.shear, Mor.seq_add, and_comm]

theorem stable_neg_iff : S.Stable h x (-f) y ↔ S.Stable h x f y :=
  ⟨fun hf => by simpa using hf.neg, Stable.neg⟩

theorem le_shear_sum {x' y'} :
    S.sum h x y ≤ S.act (.shear h f) (S.sum h x' y') ↔
    x ≤ x' ∧ y ≤ y' ∧ S.Stable h x f y' := by
  rw [← S.act_le_act (Row.Iso.shear h f).symm, act_symm_act,
    ← Row.Iso.shear_neg, shear_sum_le, stable_neg_iff]

theorem shear_sup_sum (x y : S A) :
    S.act (.shear .rfl (aid _)) (S.sum .rfl x y) ⊔ S.sum .rfl x y =
    S.sum .rfl x (x ⊔ y) := by
  apply le_antisymm
  · simp [shear_sum_le]
  · set w := _ ⊔ S.sum .rfl x y
    obtain ⟨hx, hy⟩ := (S.sum_le .rfl).mp (le_sup_right : _ ≤ w)
    refine (S.sum_le .rfl).mpr ⟨hx, stable_sup_left.mpr ⟨?_, hy⟩⟩
    have h₁ := (S.stable_iso (S.sum .rfl x y) w (.shear .rfl (aid _))).mpr le_sup_left
    have h₂ := ((S.stable_inl ..).seq h₁).sub hx
    simpa [Row.Iso.shear] using h₂

theorem shear_inf_sum (x y : S A) :
    S.act (.shear .rfl (aid _)) (S.sum .rfl x y) ⊓ S.sum .rfl x y =
    S.sum .rfl (x ⊓ y) y := by
  apply le_antisymm
  · set w := _ ⊓ S.sum .rfl x y
    obtain ⟨hx, hy⟩ := (S.le_sum .rfl).mp (inf_le_right : w ≤ _)
    refine (S.le_sum .rfl).mpr ⟨stable_inf_right.mpr ⟨hx, ?_⟩, hy⟩
    have h₁ := (S.stable_iso w (S.sum .rfl x y) (.shear .rfl (-aid _))).mpr (by
      rw [Row.Iso.shear_neg, ← S.act_le_act (.shear .rfl (aid _)), act_act_symm]
      exact inf_le_left)
    simpa [w, Row.Iso.shear] using hy.sub (h₁.seq (S.stable_snd ..))
  · simp [le_shear_sum]

end Shear

private theorem shear_map {C D : Ac} (F : AF C D) {X Y} (f : Mor X Y) :
    F.map (bip.shear f).hom ≫ₐ (F.bipIso X Y).hom =
    (F.bipIso X Y).hom ≫ₐ (bip.shear (F.map f)).hom := by
  -- also CutsShear
  simp [bip.shear, AF.bipIso_lift, bip.seq_lift, Mor.seq_add]

theorem stable_whisker_right_iff (z : S D) :
    S.Stable (h.mul (.refl D)) (S.mul x z) (f ▷ₐ D.obj) (S.mul y z) ↔ S.Stable h x f y := by
  rw [Stable, Stable, ← act_sumMul, ← fix_iff (u := (Row.Iso.shear h f).mul (.refl D))]
  · rw [act_mul, act_refl, mul_inj_left]
  · exact Row.Iso.ext (shear_map (tRight D.obj) f)

theorem stable_whisker_left_iff (z : S D) :
    S.Stable ((Row.Same.refl D).mul h) (S.mul z x) (D.obj ◁ₐ f) (S.mul z y) ↔ S.Stable h x f y := by
  rw [Stable, Stable, ← act_mulSum, ← fix_iff (u := (Row.Iso.refl D).mul (.shear h f))]
  · rw [act_mul, act_refl, mul_inj_right]
  · exact Row.Iso.ext (shear_map (tLeft D.obj) f)

theorem Stable.whisker_right (hf : S.Stable h x f y) (z : S D) :
    S.Stable (h.mul (.refl D)) (S.mul x z) (f ▷ₐ D.obj) (S.mul y z) :=
  (stable_whisker_right_iff _).mpr hf

theorem Stable.whisker_left (hf : S.Stable h x f y) (z : S D) :
    S.Stable ((Row.Same.refl D).mul h) (S.mul z x) (D.obj ◁ₐ f) (S.mul z y) :=
  (stable_whisker_left_iff _).mpr hf

theorem Stable.tensor (hf : S.Stable h x f y)
    {l : D.Same E} {g : Mor D.obj E.obj} {w} (hg : S.Stable l z g w) :
    S.Stable (h.mul l) (S.mul x z) (f ⊗ₐ g) (S.mul y w) := by
  have hw := (hf.whisker_right z).seq (hg.whisker_left y)
  erw [← tMap_seq, Mor.seq_aid, Mor.aid_seq] at hw
  exact hw

end LMS
end OAI.NumberTheory.Langlands
