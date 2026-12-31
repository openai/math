module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices.Saturate
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Profile

/-!
# Stacking the sequence lattice
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices

open CategoryTheory Filter Topology

variable {k : Type} [Field k] {R B C : CommAlgCat.{0} k} {P : Patch R} {A : Atlas R P}
  {s t u : P.Tile} (T : TilePrices A)

local notation "tail" => (atTop : Filter ℕ)

/-- Double-sequence filter: approximation outside, raw entry inside. -/
abbrev double := (tail).curry tail


lemma double_fst : Tendsto Prod.fst double tail :=
  tendsto_def.2 (fun p hp =>
    eventually_curry_iff.mpr ((show ∀ᶠ i in tail, i ∈ p from hp).mono (fun _ h => Eventually.of_forall (fun _ => h))))

lemma double_le {x y} (h : ∀ n, T.stamp s tail (x n) ≤ T.stamp s tail (y n)) :
    T.stamp s double (Function.uncurry x) ≤ T.stamp s double (Function.uncurry y) := by
  simp only [stamp_le] at h ⊢
  intro u hu
  exact eventually_curry_iff.mpr (Eventually.of_forall (fun n => (h n) hu))

lemma stack_exists (s : P.Tile) :
    ∃ F : (ℕ → T.Space s tail) →+ T.Space s double,
      ∀ x, F (fun n => T.stamp s tail (x n)) = T.stamp s double (Function.uncurry x) := by
  have lift (x : ℕ → T.Space s tail) : ∃ y, ∀ z,
      (∀ n, T.stamp s tail (z n) = x n) → y = T.stamp s double (Function.uncurry z) := by
    choose a ha using fun n => T.stamp_surj s tail (x n)
    exact ⟨T.stamp s double (Function.uncurry a), fun z hz =>
      le_antisymm (T.double_le (by simp [ha,hz])) (T.double_le (by simp [ha,hz]))⟩
  choose f hf using lift
  refine ⟨⟨⟨f,?_⟩,?_⟩,fun x => hf _ _ (by intros; rfl)⟩
  · rw [hf 0 (fun _ => 0) (fun n => map_zero _)]; exact map_zero _
  · intro x y
    choose a ha using fun n => T.stamp_surj _ _ (x n)
    choose b hb using fun n => T.stamp_surj _ _ (y n)
    change f _ = f x + f y
    rw [hf x _ ha,hf y _ hb,hf (x+y) (fun i => a i+b i) (by simp [ha,hb]),← map_add]
    rfl

/-- Stacking. -/
def stack (s : P.Tile) : (ℕ → T.Space s tail) →+ T.Space s double :=
  (T.stack_exists s).choose

lemma stack_stamp (x) :
    T.stack s (fun n => T.stamp s tail (x n)) = T.stamp s double (Function.uncurry x) :=
  (T.stack_exists s).choose_spec x

lemma stack_mono : Monotone (T.stack s) := by
  intro x y h
  choose a ha using fun n => T.stamp_surj _ _ (x n)
  choose b hb using fun n => T.stamp_surj _ _ (y n)
  rw [← funext ha,← funext hb,T.stack_stamp,T.stack_stamp]
  exact T.double_le (fun n => by rw [ha,hb]; exact h n)

lemma stack_abs (x) : T.stack s |x| = |T.stack s x| := by
  choose a ha using fun n => T.stamp_surj _ _ (x n)
  have e : |x| = fun n => T.stamp s tail |a n| := funext (fun n => by rw [stamp_abs,ha]; rfl)
  rw [e,← funext ha,T.stack_stamp,T.stack_stamp,← stamp_abs]; rfl

lemma stack_relay (f : B ⟶ A.F s) (x) :
    T.stack s (fun n => T.relay tail f (x n)) = T.relay double f (Function.uncurry x) :=
  T.stack_stamp (fun n i => Trop.map f.hom (x n i))

lemma stack_shield (f : B ⟶ A.F s) {x} (hx : ∀ n, T.Shield f (x n)) :
    T.Shield f (T.stack s x) := by
  choose a ha using hx
  exact ⟨_,by rw [← stack_abs,← T.stack_relay f a]; exact T.stack_mono ha⟩

open HeckeLFunctions.Lift Forms Sites

lemma stack_smul {d : Deco B} {f : B ⟶ A.F s} (hf : Wide d f)
    {r : ℝ} {m : ℕ} (hr : |r| < m) (x : ℕ → d.DSym) :
    |T.stack s (fun n => T.dread hf (r • x n))| ≤
      m • |T.stack s (fun n => T.dread hf (x n))| := by
  rw [← stack_abs,← stack_abs,← map_nsmul]
  exact T.stack_mono (fun n => T.dread_smul hf hr _)

lemma stack_nil (f : B ⟶ A.F s) {b} (hb : 0 ≤ b) {ε : ℕ → ℚ}
    (hε : 0 ≤ ε) (ht : Tendsto (fun n => (ε n : ℝ)) tail (𝓝 0)) :
    T.stack s (fun n => T.relay tail f (fun _ => ε n • b)) = 0 := by
  rw [T.stack_relay f (fun n _ => ε n • b)]
  have hb' : 0 ≤ Trop.map f.hom b := (map_zero _).ge.trans (Trop.map_mono _ hb)
  change T.stamp s double (fun i => Trop.map f.hom (ε i.1 • b)) = _
  simp only [map_smul]
  exact T.stamp_nil _ hb' (ε := ε ∘ Prod.fst) (fun _ => hε _) (ht.comp double_fst)

variable [Points k] [HaveOmega k] {D : Display k} [IsSite D]
  {V : Type} [AddCommGroup V] [Module ℝ V] [Lattice V]
  [IsOrderedAddMonoid V] [IsOrderedModule ℝ V]
  {U : Setup D V} [U.Good] {X Y : D.Test} {p : ℕ → V} {ρ : V} {ε : ℕ → ℚ}

variable (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (ht : Tendsto (fun n => (ε n : ℝ)) tail (𝓝 0))
  (hp : ∀ n, |p n| ≤ (ε n : ℝ) • ρ)

include hρ hε ht hp

lemma stack_profile {x : ℕ → VAt U.ds X} (hx : ∀ n, ∃ t, U.ext.Presented t (p n) (x n))
    {f : X.base.unop ⟶ A.F s} (hf : Wide (U.dec X) f) :
    T.Shield f (T.stack s (fun n => T.dread hf (x n))) := by
  obtain ⟨_,hg⟩ := Setup.Good.gates X _ _ (U.ord.fits_support ρ) hρ
  have one (n) : ∃ a, |T.dread hf (x n)| ≤ T.relay tail f a +
      T.relay tail hf.mer (fun _ => ε n • U.pole hg.denom) := by
    obtain ⟨_,hx⟩ := hx n
    obtain ⟨_,hy,e,he⟩ := Setup.profile_estimate hx hg (hε n) (hp n)
    rw [← e]; exact T.estimate hf (i := 𝟙 _) hy he
  choose a ha using one
  refine ⟨Function.uncurry a,?_⟩
  rw [← stack_abs,← T.stack_relay f a]
  apply le_trans _ (add_zero _).le
  rw [← T.stack_nil hf.mer (U.pole_nonneg hg.denom) hε ht,← map_add]
  exact T.stack_mono ha

lemma stack_reduced (ha : ∀ q, ∃ t, ∃ x : VAt U.ds X, U.red.Presented t q x)
    {i : Y ⟶ X} {a} (hi : IsPrincipal (baseMap i) a)
    (hc : FppfClosed X.base.unop)
    {y : ℕ → VAt U.ds Y} (hy : ∀ n, ∃ t, U.red.Lifted t (p n) (y n))
    {g : Y.base.unop ⟶ A.F s} (hg : Wide (U.dec Y) g) :
    T.Shield ((baseMap i).unop ≫ g) (T.stack s (fun n => T.dread hg (y n))) := by
  choose t x hx using fun n => ha (p n)
  have hf := hg.pre (U.family.hom i) hc
  have h := T.stack_profile hρ hε ht hp (fun n => ⟨_,(hx n).1⟩) hf
  rw [← sub_add_cancel (T.stack s _) (T.stack s (fun n => T.dread hf (x n))),← map_sub]
  refine Shield.add (T.stack_shield _ ?_) h
  intro n
  rw [Pi.sub_apply,T.map_dread hf (U.family.hom i) hg rfl,← map_sub]
  obtain ⟨_,hy⟩ := hy n
  exact T.star_support Setup.Good.exact hi hc hg (U.tight.diff_reduce hy ((hx n).lifted.res i))

end OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices
