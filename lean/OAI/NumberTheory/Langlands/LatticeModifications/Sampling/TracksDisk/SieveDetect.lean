module

import Mathlib.Data.Fin.Tuple.Sort
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Polar
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Stock

/-! # Building detectors from dial coordinates -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Shell

variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {r : ℕ}

/-- The shell coordinates on the disk are normalized dials up to
the common deperfection power P. These are the raw data to build a
detector, given pair-detection of agreement on dials. -/
structure TracksDisk
    (R : ℝ → (ι → unitBall K) → (ι → unitBall K) → Prop)
    (dial : Node r K → ι → unitBall K) (α : unitBall K)
    (P : ℕ) (S : Shell r K) (w : Vec r ℝ) (c : ℝ) : Prop where
  coord (i : ι) :
    ∃ g h : InRoot r K, ∀ x, S.At w x →
      h.val x ≠ 0 ∧ ∃ z : unitBall K, g.val x / h.val x = z ∧ dial x i = α * z ^ P
  visible (x z) : S.At w x → R c (dial x) (α • z) → ∃ y, S.At w y ∧ dial y = α • z
  agree (x y) : S.At w x → S.At w y → R c (dial x) (dial y) →
    ∀ i, ‖x.y i - y.y i‖ < ‖x.y i‖


namespace TracksDisk
open MvPolynomial

variable (s : Sieve ι K) (e : Fin r ≃ ι) (P : ℕ)

private def power (x : Fin r → unitBall K) (i : ι) : unitBall K :=
  x (e.symm i) ^ P

private def fn (x y : Fin r → K) (i : Fin r) : K :=
  (s.f (e i)).eval₂ (unitBall K).subtype
    (Sum.elim (fun j => x (e.symm j) ^ P) (fun j => y (e.symm j) ^ P))

private lemma poly (i) :
    PolyDisk fun z => fn s e P (z ∘ Sum.inl) (z ∘ Sum.inr) i := by
  refine ⟨(s.f (e i)).eval₂ (C.comp (unitBall K).subtype) (Sum.elim
    (fun j => X (.inl (e.symm j)) ^ P) (fun j => X (.inr (e.symm j)) ^ P)),fun z _ => ?_⟩
  rw [eval_eval₂]
  dsimp only [fn]
  congr 1
  · ext; simp
  · funext j
    cases j <;> simp

private abbrev vals (x : Fin r → unitBall K) : Fin r → K := fun i => x i

private lemma vals_fn (x y : Fin r → unitBall K) (i) :
    fn s e P (vals x) (vals y) i =
      s.run (power e P x) (power e P y) (e i) := by
  unfold fn Sieve.run
  rw [← Subring.subtype_apply, eval₂_comp]
  congr 1
  funext j
  cases j <;> rfl

private lemma vals_lift {x : Fin r → K} (h : InDisk x) :
    ∃ y, vals y = x :=
  ⟨fun i => ⟨_,h i⟩,rfl⟩

private lemma mono (he : Monotone (s.rank ∘ e)) (hm : s.Monic) (x) (hx : InDisk x) :
    MonOfPower (P*s.Q) (fn s e P x) := by
  obtain ⟨x,rfl⟩ := vals_lift hx
  constructor
  · intro y hy i
    obtain ⟨y,rfl⟩ := vals_lift hy
    rw [vals_fn]
    exact (s.run _ _ _).property
  intro i y z hy hz h
  obtain ⟨y,rfl⟩ := vals_lift hy
  obtain ⟨z,rfl⟩ := vals_lift hz
  rw [vals_fn, vals_fn, pow_mul, pow_mul]
  have m (j) (hj : s.rank j < s.rank (e i)) :
      ‖power e P y j - power e P z j‖ < 1 := by
    have hji : e.symm j < i :=
      lt_of_not_ge fun le => hj.not_ge (by simpa using he le)
    obtain ⟨k,hk⟩ := sub_dvd_pow_sub_pow (y (e.symm j)) (z (e.symm j)) P
    rw [power,power,hk]
    refine (norm_mul_le ..).trans_lt ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) k.property).trans_lt (h _ hji)
  have := hm (e i) (power e P x) (power e P y) (power e P z) m
  simp only [power, e.symm_apply_apply] at this
  exact this

variable {P}
variable {R : ℝ → (ι → unitBall K) → (ι → unitBall K) → Prop}
variable {dial : Node r K → ι → unitBall K} {α : unitBall K}
variable {S : Shell r K} {w : Vec r ℝ} {a c d ratio : ℝ}

omit [IsUltrametricDist K] in
private lemma vg_depth (ha : vg K a) (hc : vg K c) (n : ℕ) :
    vg K (n * (c-a)) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hc
  exact ⟨(y/x)^n, by rw [norm_pow,norm_div,hx,hy,← Real.exp_sub,← Real.exp_nat_mul]; congr 1; ring⟩

lemma detect [Finite ι] (card : Nat.card ι = r)
    (hP : 0 < P) (inj : Function.Injective (fun z : unitBall K => z^P))
    (h : TracksDisk R dial α P S w c) (pair : PairTest R) (equiv : Equivalence (R d))
    (ha : 0 < a) (hα : ‖α‖ = Real.exp (-a))
    (hac : a < c) (hcd : c < d) (hc : vg K c) (hd : vg K d)
    (hr : ratio * (c-a) < d-a) :
    ∃ T : Stock.Detect K r, T.Works S w ∧ ratio * T.c < T.d ∧
      T.d - T.c = T.scale * (d-c) ∧ T.n = P * T.scale ∧
      ∀ x y, S.At w x → S.At w y → (T.Close x y ↔ R d (dial x) (dial y)) := by
  classical
  have va : vg K a := ⟨α,hα⟩
  have nz : α ≠ 0 := norm_pos_iff.mp (hα ▸ Real.exp_pos _)
  obtain ⟨s,hm,signal⟩ := pair ha α hα d
  obtain ⟨e,he⟩ : ∃ e : Fin r ≃ ι, Monotone (s.rank ∘ e) :=
    let f : Fin r ≃ ι := (Finite.equivFinOfCardEq card).symm
    ⟨(Tuple.sort (s.rank ∘ f)).trans f, Tuple.monotone_sort (s.rank ∘ f)⟩
  have hq : 0 < (s.Q : ℝ) := by exact_mod_cast s.pos
  choose g t cf using h.coord
  choose! z cz using fun i x hx => (cf i x hx).2
  let u (x : Node r K) : Fin r → unitBall K := fun i => z (e i) x
  have ux {x} (hx : S.At w x) : dial x = α • power e P (u x) :=
    funext fun i => by simpa [power,u] using (cz i x hx).2
  let T : Stock.Detect K r := {
    scale := s.Q
    n := P*s.Q
    f := fn s e P
    c := s.Q * (c-a)
    d := s.Q * (d-a)
    z x := vals (u x)
  }
  have hits {b} (hb : b ∈ Set.Icc a d) {x} (hx : S.At w x) (y) :
      T.Hits (s.Q * (b-a)) x (vals y) ↔ R b (dial x) (α • power e P y) := by
    rw [ux hx,signal b hb,← e.forall_congr_right]
    unfold Detector.Hits
    dsimp only [T]
    simp_rw [vals_fn]
    rfl
  have close (x y) (hx : S.At w x) (hy : S.At w y) :
      T.Close x y ↔ R d (dial x) (dial y) := by
    rw [ux hy]
    exact hits ⟨(hac.trans hcd).le,le_rfl⟩ hx _
  refine ⟨T,?_,?_,by dsimp [T]; ring,rfl,close⟩
  · refine
      { pos := Nat.mul_pos hP s.pos
        depths := ⟨mul_pos hq (sub_pos.mpr hac),
          mul_lt_mul_of_pos_left (by linarith) hq, vg_depth va hc _, vg_depth va hd _⟩
        poly := poly s e P
        monic := mono s e P he hm
        disk := fun x _ i => (u x i).property
        coord := fun i => ⟨_,_,fun x hx => ⟨(cf (e i) x hx).1,(cz (e i) x hx).1.symm⟩⟩
        visible := ?_
        agree := ?_
        equiv := ?_ }
    · intro x y hx hy hxy
      obtain ⟨y,rfl⟩ := vals_lift hy
      obtain ⟨l,hl,hl'⟩ := h.visible x _ hx ((hits ⟨hac.le,hcd.le⟩ hx _).mp hxy)
      refine ⟨l,hl,congrArg vals (funext fun i => inj ?_)⟩
      rw [ux hl] at hl'
      simpa [power,nz] using congrFun hl' (e i)
    · intro x y hx hy hxy
      apply h.agree _ _ hx hy
      rw [ux hy]
      exact (hits ⟨hac.le,hcd.le⟩ hx _).mp hxy
    · simp_rw [fun x y => close _ _ (Subtype.property x) (Subtype.property y)]
      exact equiv.comap _
  · dsimp [T]
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left hr hq

end TracksDisk
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
