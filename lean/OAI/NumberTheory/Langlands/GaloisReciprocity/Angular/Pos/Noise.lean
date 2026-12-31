module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Pos.CMPositive
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Guard

/-!
# Positive noise kit
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Pos

namespace Noise

variable {A : Type} [AddCommGroup A]

/-- Usually, the noise value can absorb any shift satisfying P. -/
def Margin (q : Noise A) (ε : ℝ) (P : A → Prop) : Prop :=
  Usual ε (fun t => ∀ a, P a → ∃ t', q.jitter t + a = q.jitter t')

variable {q : Noise A} {L : ℝ} {S P : A → Prop}

lemma Margin.stable (hq : Margin q (err L) P) (h : ∀ a, S a → P a) :
    q.Stable L S := by
  unfold Margin at hq
  constructor
  · intro X _ f g ε hf
    refine ⟨Equiv.refl A, (hq.snd.and hf.fst).imp ?_⟩
    rintro ⟨x,t⟩ ⟨ht, hx⟩
    obtain ⟨u,hu⟩ := ht _ (h _ hx)
    refine ⟨u, ?_⟩
    simpa [read, ← hu] using show f x + q.jitter t =
      g x + (q.jitter t + (f x - g x)) by abel
  · intro X Y _ a f g o ε hf
    let e : Equiv.Perm (Y × A) :=
      ⟨fun x => (x.1,x.2-o x.1), fun x => (x.1,x.2+o x.1), by intro; simp, by intro; simp⟩
    refine ⟨e, (hq.snd.and hf.fst).imp ?_⟩
    rintro ⟨x,t⟩ ⟨ht,hx⟩
    obtain ⟨u,hu⟩ := ht _ (h _ hx)
    refine ⟨u, Prod.ext rfl ?_⟩
    simp only [e, Equiv.coe_fn_mk, read, ← hu]
    abel

lemma Margin.shear {q' : Noise A} {T : A → A} (hq : Margin q' (err L) P)
    (hm : ∀ x y, T (x+y) = T x + T y)
    (h : ∀ t a, S a → P (T (q.jitter t) - a)) :
    q.Shear q' L S T := by
  intro X _ x y z hz
  unfold Margin at hq
  let e : Equiv.Perm (A × A) :=
    ⟨fun x => (x.1,x.2+T x.1), fun x => (x.1,x.2-T x.1), by intro; simp, by intro; simp⟩
  refine ⟨e, hq.snd.snd.imp ?_⟩
  rintro ⟨a,t,t'⟩ ht
  obtain ⟨u,hu⟩ := ht _ (h t _ (hz a))
  refine ⟨(t,u), Prod.ext rfl ?_⟩
  simp only [e, Equiv.coe_fn_mk, read, ← hu, hm]
  abel

end Noise

section

variable {N m : ℕ} [NeZero m]

private def liftOne (h : m ≤ N) : ZMod m ↪ ZMod N where
  toFun x := x.val
  inj' x y e := by
    have he := congrArg ZMod.val e
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt _) h)] at he
    exact ZMod.val_injective m he

private lemma moveOne (h : m ≤ N) {x : ZMod m} {R : ℝ} (hx : Guard R x) {u : ℤ}
    (hu : |(u : ℝ)| ≤ R) :
    liftOne h x + (u : ZMod N) = liftOne h (x+u) := by
  simpa [liftOne] using congrArg (fun i : ℤ => (i : ZMod N)) (hx.val_add hu).symm

private def boxedZ (h : m ≤ N) (J : ℕ) : Noise (Z N J) where
  D := Z m J
  jitter := ⟨fun x j => liftOne h (x j), fun _ _ he => funext fun j =>
    (liftOne h).injective (congrFun he j)⟩

private def boxedW (h : m ≤ N) (d J : ℕ) : Noise (W N d J) where
  D := W m d J
  jitter := ⟨fun x l j => ⟨liftOne h (x l j).re, liftOne h (x l j).im⟩, by
    intro x y he
    funext l j
    have he' := congrFun (congrFun he l) j
    exact QuadraticAlgebra.ext ((liftOne h).injective (congrArg QuadraticAlgebra.re he'))
      ((liftOne h).injective (congrArg QuadraticAlgebra.im he'))⟩

end

variable {L : ℝ} {N d J : ℕ}

private def slimZ (L : ℝ) (i : ℤ) (z : Z N J) : Prop :=
  ∀ j, ∃ a : ℤ, BD L i (a : ℝ) ∧ z j = a

private def slimW (L : ℝ) (i : ℤ) (w : W N d J) : Prop :=
  ∀ l j, ∃ a : GaussianInt, BD L i (a : ℂ) ∧ w l j = reduceTint N a

private structure Quality (L : ℝ) (a : ℤ) (w : Noise (W N d J)) (z : Noise (Z N J)) :
    Prop where
  marginZ : z.Margin (err L) (slimZ L (a-20))
  marginW : w.Margin (err L) (slimW L (a-20))
  jitterZ (t) : slimZ L (a+1) (z.jitter t)
  jitterW (t) : slimW L (a+1+1) (w.jitter t)
  cardW : (Nat.card w.D : ℝ) ≤ (Real.exp L ^ 101) ^ (2*d*J)
  cardZ : (Nat.card z.D : ℝ) ≤ (Real.exp L ^ 101) ^ J

variable [Tall L]

private lemma exists_quality (hN : cost L 2000 ≤ N) (hd : (d : ℝ) ≤ Real.exp L)
    (hJ : (J : ℝ) ≤ Real.exp L) (a : ℤ) (ha : 20 ≤ a) (ha' : a ≤ 100) :
    ∃ w : Noise (W N d J), ∃ z : Noise (Z N J), Quality L a w z := by
  obtain ⟨m, hm, hlo, hup⟩ := exists_mesh_size L a (by omega)
  have : NeZero m := ⟨hm.ne'⟩
  have h101 : (m : ℝ) ≤ Real.exp L ^ 101 :=
    hup.trans (cost_le (by omega : a+1 ≤ 101))
  have h : m ≤ N := Nat.cast_le.mp (hup.trans ((cost_le (by omega)).trans hN))
  have hv (x : ZMod m) : BD L (a+1) ((x.val : ℤ) : ℝ) := by
    rw [Int.cast_natCast]
    exact BD.nn (Nat.cast_nonneg _) ((Nat.cast_le.mpr x.val_lt.le).trans hup)
  have hg := usual_guard_cost (by omega : 0 ≤ a-20) hlo
  refine ⟨boxedW h d J, boxedZ h J, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← cost_neg_ten]
    refine ((Usual.all_fin hJ (fun j => hg.eval j)).relax (by omega)).imp ?_
    intro x hx z hz
    choose u hu hu' using hz
    refine ⟨fun j => x j + u j, funext fun j => ?_⟩
    change liftOne h (x j) + z j = _
    rw [hu']
    exact moveOne h (hx j) (hu j)
  · rw [← cost_neg_ten]
    have hgt := (hg.fst.meet hg.snd).equiv (QuadraticAlgebra.equivProd (-1) 0)
    refine ((Usual.all_fin hd (fun l => (Usual.all_fin hJ (fun j => hgt.eval j)).eval l)).relax
      (by omega)).imp ?_
    intro x hx w hw
    choose u hu hu' using hw
    refine ⟨fun l j => x l j + reduceTint m (u l j), funext fun l => funext fun j => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, hu']
    have hr := (hx l j).1
    have hi := (hx l j).2
    refine QuadraticAlgebra.ext (moveOne h hr (u := (u l j).re) ?_)
      (moveOne h hi (u := (u l j).im) ?_)
    · simpa using (hu l j).re.abs_le
    · simpa using (hu l j).im.abs_le
  · intro t j
    change Z m J at t
    exact ⟨_, hv (t j), (Int.cast_natCast _).symm⟩
  · intro t l j
    change W m d J at t
    refine ⟨⟨(t l j).re.val, (t l j).im.val⟩, BD.of_re_im ?_ ?_, ?_⟩
    · rw [GaussianInt.re_toComplex]; exact hv _
    · rw [GaussianInt.im_toComplex]; exact hv _
    · exact QuadraticAlgebra.ext (Int.cast_natCast _).symm (Int.cast_natCast _).symm
  · change (Nat.card (W m d J) : ℝ) ≤ _
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, card_tint, mul_right_comm (2:ℕ), pow_mul, pow_mul]
    push_cast
    gcongr
  · change (Nat.card (Z m J) : ℝ) ≤ _
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
    gcongr

lemma exists_good_noise (hN : cost L 2000 ≤ N) (hd : (d : ℝ) ≤ Real.exp L)
    (hJ : (J : ℝ) ≤ Real.exp L) :
    ∃ K : Kit N d J, K.Good L := by
  let a (b : Bool) := if b then (100 : ℤ) else 50
  have ha (b) : 20 ≤ a b - 20 := by cases b <;> unfold a <;> decide
  choose w z q using fun b => exists_quality hN hd hJ (a b) (by have := ha b; omega)
    (by cases b <;> unfold a <;> decide)
  refine ⟨⟨w, z⟩, fun i => (q i).cardW, fun i => (q i).cardZ, ?_, ?_, ?_, ?_⟩
  · intro i
    apply (q i).marginW.stable
    intro x hx l j
    obtain ⟨t, ht, ht'⟩ := hx l j
    exact ⟨t, BD.relax (i := 20) ht (ha i), ht'⟩
  · intro i
    apply (q i).marginZ.stable
    intro x hx j
    obtain ⟨t, ht, ht'⟩ := hx j
    exact ⟨t, BD.relax (i := 20) ht (ha i), ht'⟩
  · apply (q true).marginZ.shear (by simp)
    intro t x hx j
    obtain ⟨u, hu, hu'⟩ := (q false).jitterZ t j
    obtain ⟨v, hv, hv'⟩ := hx j
    change BD L 20 (v : ℝ) at hv
    refine ⟨u-v, ?_, ?_⟩
    · rw [Int.cast_sub]
      exact (hu.sub hv).relax (by unfold a; decide)
    · change (z false).jitter t j - x j = _
      rw [Int.cast_sub, hu', hv']
  · intro g hg
    apply (q true).marginW.shear (fun x y => funext fun l => funext fun j => mul_add ..)
    intro t x hx l j
    obtain ⟨u, hu, hu'⟩ := (q false).jitterW t l j
    obtain ⟨v, hv, hv'⟩ := hx l j
    change BD L 20 (v : ℂ) at hv
    refine ⟨g l * u - v, ?_, ?_⟩
    · have hg' : BD L 1 (g l : ℂ) := by rw [BD, cost_one]; exact hg l
      rw [map_sub, map_mul]
      exact ((hg'.mul hu).sub hv).relax (by unfold a; decide)
    · change _ * (w false).jitter t l j - x l j = _
      rw [map_sub, map_mul, hu', hv']

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Pos
