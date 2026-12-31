module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lustre

/-! # Through a shortening chord -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Filter Topology Wall

variable {A : Type} [CommRing A] {L : Lustre A}
    {d : ℕ} {i : Fin d} {N : Cone d} {t : Fin d → ℝ}

/-- The arc follows the section with small coefficients. -/
structure Stay (L : Lustre A) (i : Fin d) (t : Fin d → ℝ)
    (x : Fin d → A) (a : A) (g : ∀ j : Fin d, j < i → A) : Prop where
  front (j : Fin d) (h : j < i) : x j = g j h * a
  coeff (j : Fin d) (h : j < i) : L.n (g j h) ≤ Real.exp (-t j)
  head : L.n (x i - a) < 1

variable {x : Fin d → A} {a : A} {g : ∀ j : Fin d, j < i → A}
lemma Stay.clear (ht : N.Level i.val t) (s : Stay L i t x a g)
    {y u} (k : L.shade.Tracks N x y u)
    (j) (h : j < i) :
    L.n (y j - g j h * y i) < Real.exp (-t j) := by
  have e (j : Fin d) (hj : j ≤ i) : L.n (y j - u * x j) < Real.exp (-t j) := by
    refine k.err ht j hj fun b hb => ?_
    rw [s.front b (hb.trans_le hj),L.mul]
    exact (mul_le_of_le_one_right (L.nonneg _) (L.le_one _)).trans (s.coeff ..)
  have m : L.n (u * a - y i) < 1 := by
    rw [L.sub_comm, show y i - u * a = (y i - u * x i) + u * (x i - a) by ring]
    refine (L.add ..).trans_lt (max_lt ?_ ?_)
    · simpa [ht.zero (i := i) le_rfl] using e i le_rfl
    rw [L.mul,k.full,one_mul]
    exact s.head
  rw [show y j - g j h * y i = y j - u * x j + g j h * (u * a - y i) by rw [s.front j h]; ring]
  refine (L.add ..).trans_lt (max_lt (e _ h.le) ?_)
  rw [L.mul]
  exact (mul_le_mul_of_nonneg_right (s.coeff ..) (L.nonneg _)).trans_lt
    (mul_lt_of_lt_one_right (Real.exp_pos _) m)

variable {G : Ground} {F : FieldOver G} {I : Type} {U : UFrame I} {T : TwoStage F U}
open scoped Ultra

lemma stay_step
    {g : ∀ j : Fin d, j < i → T.W} {a x}
    (ht : N.Level i.val t) (s : Stay T.lustre i t x a g)
    {y u} (k : T.lustre.shade.Tracks N x y u)
    (coeff : ∀ j h, ∃ b, T.generic (g j h) = U.cls b ∧
      ∀ᶠ n in U.f, ‖b n‖ ≤ Real.exp (-t j))
    (f : I → Fin d → unitBall F.K)
    (hy : ∀ j, T.generic (y j) = U.cls fun n => (f n j : F.K))
    (p : I → ℝ) (hp : Tendsto p U.f (𝓝 0))
    (head : ∀ᶠ n in U.f, ‖f n i‖ ≤ Real.exp (-p n)) :
    ∀ᶠ n in U.f, ∀ j, ‖f n j‖ ≤ Real.exp (-Cone.step i.val t 1 (p n) j) := by
  apply eventually_all.mpr
  intro j
  rcases lt_trichotomy j.val i.val with l|l|l
  · obtain ⟨b,bg,m⟩ := coeff j l
    let z n := b n * (f n i : F.K)
    have e : T.generic (y j - g j l * y i) = U.cls fun n => (f n j : F.K) - z n := by
      rw [map_sub,map_mul,bg,hy,hy]; rfl
    have r := (T.lustre_lim e).eventually_lt ((hp.const_add (t j)).neg.rexp)
      (by simpa using s.clear ht k j l)
    filter_upwards [r,m,head] with n h gm xm
    simp only [Cone.step,l,ite_true,one_mul]
    rw [show ‖f n j‖ = ‖(f n j : F.K) - z n + z n‖ by rw [sub_add_cancel]; rfl]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le h.le ?_)
    rw [show z n = _ * _ from rfl,norm_mul,neg_add,Real.exp_add]
    exact mul_le_mul gm xm (norm_nonneg _) (Real.exp_pos _).le
  · obtain rfl := Fin.ext l
    simpa [Cone.step,ht.zero (i := j) le_rfl]
  · exact .of_forall fun n => by
      simpa [Cone.step,not_lt.mpr l.le,Ne.symm l.ne,ht.zero l.le] using (show ‖f n j‖ ≤ 1 from F.lustre.le_one (f n j))

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
