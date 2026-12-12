module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Probe

/-!
# Probes are rational

They kill diagrams with pointwise torsion cohomology.
In particular they invert termwise injections admitting denominator clearing.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK

open Cx

variable {C : Type*} [Category* C]

namespace Probe

variable (F : Probe C)
variable {P Q : C ⥤ Cx.{0}}

lemma null_of_torsion
    (h : ∀ a i (x : (P.obj a).H i), ∃ n : ℕ, 0 < n ∧ n • x = 0) : F.Null P := by
  let t : ∀ _ : ℕ, P ⟶ P := fun n => (n+1) • 𝟙 P
  have acyc : F.Null (telF t) := by
    refine F.null_of_acyclic fun a i => ?_
    have T := (tel.isHColim (fun n => (t n).app a)) i
    apply subsingleton_of_forall_eq 0
    intro z
    obtain ⟨k,x,rfl⟩ := T.surj z
    obtain ⟨n,hn,hx⟩ := h a i x
    obtain ⟨m,e,d⟩ : ∃ m ≥ k, n ∣ m+1 := by
      have le : k+1 ≤ n * (k+1) := Nat.le_mul_of_pos_left _ hn
      exact ⟨n*(k+1)-1, by omega, by rw [Nat.sub_add_cancel (by omega)]; simp⟩
    have w : ((t m).app a).H i = (m+1) • AddMonoidHom.id _ := by
      have z := map_nsmul (Cx.Hom.HAdd (P.obj a) (P.obj a) i) (m+1) (.id _)
      simp [t]
      simpa only [Hom.HAdd_apply, Hom.id_H] using! z
    have hx' : (m+1) • x = 0 := by
      obtain ⟨c,hc⟩ := d
      rw [hc, mul_comm, mul_smul, hx, smul_zero]
    refine (T.comm (Nat.le_succ_of_le e) x).symm.trans ?_
    dsimp only
    rw [tel.step_succ _ e, Hom.comp_H, AddMonoidHom.comp_apply, w, AddMonoidHom.smul_apply,
      AddMonoidHom.id_apply, ← map_nsmul, hx', map_zero, map_zero]
    rfl
  intro i
  have inj (n) : Function.Injective (F.map (steps t (Nat.zero_le n)) i) := by
    induction n with
    | zero =>
      rw [steps_refl, map_id]; exact Function.injective_id
    | succ n ih =>
      have w : F.map (t n) i = (n+1) • F.map (𝟙 P) i :=
        map_nsmul (F.mapAdd P P i) _ _
      rw [steps_succ _ (Nat.zero_le n), map_comp, w, map_id]
      intro x y e
      apply ih
      apply (Function.LeftInverse.injective (f := fun v => ((n+1 : ℕ) : ℚ) • v)
        (inv_smul_smul₀ (Nat.cast_ne_zero.mpr (by omega))))
      dsimp only
      rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
      exact e
  constructor
  intro x y
  obtain ⟨n,_,e⟩ := (F.tel t i).eq (i := 0) (x := x) (y := y) ((acyc i).allEq _ _)
  exact inj n e

end Probe

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def Clears (f : A →+ B) (x : B) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n • x ∈ f.range

lemma Clears.map (f : A →+ B) (x : A) : Clears f (f x) :=
  ⟨1, Nat.succ_pos _, by rw [one_smul]; exact ⟨x,rfl⟩⟩

lemma Clears.zero (f : A →+ B) : Clears f 0 := by
  rw [← map_zero f]
  exact .map ..

variable {f : A →+ B} {x y : B}

lemma Clears.add (hx : Clears f x) (hy : Clears f y) : Clears f (x+y) := by
  obtain ⟨n,h,p⟩ := hx
  obtain ⟨m,g,q⟩ := hy
  refine ⟨n*m, Nat.mul_pos h g, ?_⟩
  rw [smul_add]
  exact add_mem (by rw [mul_comm, mul_smul]; exact nsmul_mem p _)
    (by rw [mul_smul]; exact nsmul_mem q _)

lemma Clears.smul [Module ℚ B] (hx : Clears f x) (r : ℚ) : Clears f (r • x) := by
  obtain ⟨n,h,p⟩ := hx
  refine ⟨r.den*n, Nat.mul_pos (Rat.den_pos _) h, ?_⟩
  rw [mul_smul, smul_comm n, ← Nat.cast_smul_eq_nsmul ℚ r.den, ← mul_smul,
    mul_comm, Rat.mul_den_eq_num, Int.cast_smul_eq_zsmul]
  exact zsmul_mem p _

structure RationalMono {X Y : Cx} (f : X ⟶ₖ Y) : Prop where
  mono : ∀ i, Function.Injective (f.f i)
  clears : ∀ i x, Clears (f.f i) x

namespace RationalMono

variable {X Y : Cx} {f : X ⟶ₖ Y}

private lemma cl_nat {i} {x : X.E i} (hx : X.Cycle x) (n : ℕ) :
    X.cl (n • x) = n • X.cl x := by
  simpa only [natCast_zsmul] using cl_zsmul (n:ℤ) hx

lemma clears_H (h : RationalMono f) (i) (y : Y.H i) :
    Clears (f.H i) y := by
  obtain ⟨z,hz,rfl⟩ := cl_surj y
  obtain ⟨n,hn,w,hw⟩ := h.clears i z
  have cyc : X.Cycle w := by
    rw [Cx.cycle_iff (show i+1 = _ from rfl)]
    apply h.mono
    rw [← Hom.comm, hw, map_nsmul, hz.d_zero, smul_zero, map_zero]
  exact ⟨n,hn,X.cl w, by rw [Hom.H_cl _ cyc, hw, cl_nat hz]⟩

lemma torsion (h : RationalMono f) (i) (y : (cone f).H i) :
    ∃ n : ℕ, 0 < n ∧ n • y = 0 := by
  obtain ⟨i,rfl⟩ : ∃ j, j+1 = i := ⟨_, sub_add_cancel ..⟩
  obtain ⟨z,hz,rfl⟩ := cl_surj y
  obtain ⟨n,hn,w,hw⟩ := h.clears _ (cone.fst z)
  have b : n • z = (cone f).d rfl (cone.mk 0 w) := by
    apply cone.ext
    · simp [hw]
    · rw [map_nsmul, cone.snd_d, cone.snd_mk]
      apply h.mono
      rw [map_nsmul, map_neg, ← Hom.comm, hw, map_nsmul, ← smul_neg]
      exact congrArg _ (eq_neg_of_add_eq_zero_right ((cone.cycle_iff _).mp hz).1)
  exact ⟨n, hn, by rw [← cl_nat hz, b, cl_d]⟩

end RationalMono

lemma Probe.weq_of_rationalMono (F : Probe C) {P Q : C ⥤ Cx.{0}} (f : P ⟶ Q)
    (h : ∀ a, RationalMono (f.app a)) :
    F.Weq f :=
  (F.weq_iff_null_cone f).mpr (F.null_of_torsion fun a => (h a).torsion)

end OAI.NumberTheory.Transcendence.MixedTate.DAK
