module

public import OAI.NumberTheory.Langlands.LatticeModifications.Brisk
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Gauze
public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Request
public import OAI.NumberTheory.Langlands.LatticeModifications.Laminate

import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wool
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-!
# Supply from spotlight geometry
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin

open Analysis.Langlands

open Real Filter FieldSetup Digit

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

/-- Spotlight hypothesis on the required test class. -/
@[expose] def Lit (q : l.Quake) : Prop :=
  ∀ {w} (X : q.Loupe w) {c} (_ : q.Toll c)
    {gap} (_ : 0 < gap)
    {z} (_ : q.shape.Clear w p ((p : ℝ)*c + gap) z)
    (i : S.clock.Osc)
    {t J j} (_ : Ordered p q.shape (w i.1) t)
    (_ : Slot S J t i.1 j)
    (_ : J.depth = z i + gap)
    (_ : J.Open),
      ∃ good, Nonempty (Spotlight X.center (w i.1) t i.1 j J good) ∧
        ∀ d ∈ seats z gap, Pitched p d →
        ∀ y ∈ X.shell d, good y (d i) (Target X y d)

private noncomputable def layers (m : Micro) : ℕ := ⌈m.lg ^ 2⌉₊

private lemma many (p : Nat.Primes) (r d : ℕ)
    (K C B : ℝ) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ m in comap Micro.M atTop,
      K * (p : ℝ)^(1 + 2 * layers m * r) ≤ m.coarse ∧
      ((1 + 2 * layers m * r : ℕ) : ℝ) * d * logP p ≤ m.lg ^ 100 ∧
      m.M^300 * C ≤ (p : ℝ)^(layers m) * g ∧
      B ≤ m.M^300 := by
  apply Growth.eventually
  intro U hu
  have hm : BigMicro U (fun i => i) := tendsto_iff_comap.mpr hu
  have hp : 1 < (p : ℝ) := Nat.one_lt_cast.mpr p.property.one_lt
  refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_))
  · growth unfold [Micro.coarse, Micro.bandwidth, layers] [hm.scale,hp]
  · growth unfold [layers] [hm.scale]
  · growth unfold [layers] [hm.scale,hp,hg]
  · growth [hm.scale]

private lemma hour {t : S.clock.Color} (i : S.clock.Panel) :
    -‖t‖ ≤ (S.dial t none).zeroHour (S.clock.reads i) := by
  have h (j) : -‖t‖ ≤ t j :=
    (abs_le.mp (by simpa using norm_le_pi_norm t j)).1
  cases i with
  | inl i =>
    let d := S.dial t none
    change _ ≤ sInf (Set.range d.t₁)
    refine le_csInf ⟨_,i,rfl⟩ ?_
    rintro _ ⟨j,rfl⟩
    exact h (S.clock.onset (.inl j))
  | inr i =>
    exact h (S.clock.onset (.inr i))

theorem supply_of_lit [HaveBridge] [HaveKinematics] [ShellBaseAPI] [Casting]
    (h : ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {p : Nat.Primes} (l : S.Scope p), l.HeightLaws ∧ ∀ q : l.Quake, q.Ahead ∧ Lit q) :
    Supply := by
  constructor
  intro F _ _ S p l y s T hk ho
  obtain ⟨width,hw,slot⟩ := exists_request_slot hk (fun t ht => (ho t ht).1.basic)
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn continuousOn_id
  refine ⟨width,hw.1,?_⟩
  intro n B g _ hg
  obtain ⟨K,_,k⟩ := (h l).1.site_bound D n (S.levels.isCompact n)
  filter_upwards [eventually_all.mpr (fun i : S.clock.Osc =>
    many p (Fintype.card S.clock.Panel) (Fintype.card (S.Idx (S.clock.reads i.1)))
      K (exp (Fintype.card S.clock.Osc + D)) (exp D * (B+g)) hg)] with m hm
  intro q e c hc qt w X hx t ht u hu z hb hz i he j hj r hr
  subst y s
  obtain ⟨ha,hl⟩ := (h l).2 q
  have ht' := ho t ht
  have ug := mul_pos hu hg
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast p.property.two_le
  have zi := lt_of_le_of_lt (by positivity : 0 ≤ (p : ℝ) * c + u*g) (hz.pos i)
  let J := request S.clock t z (u*g) i j r
  have op : J.Open := request_open hr.1 (add_pos zi ug)
  obtain ⟨_,⟨P⟩,good⟩ :=
    hl X qt ug hz i ht' (slot t ht z (u*g) i j r hr.2) rfl op
  have D' : ‖t‖ ≤ D := hD t ht
  let x := X.center.site (w i.1)
  obtain ⟨kl,height,dur,cap⟩ := hm i
  refine Spotlight.offer P op ?_ ?_
    (x.realized.glaze (S.dial t none) (S.clock.reads i.1) j (layers m))
    (fun y => l.kinematics.site_sane _ (subset_closure ht') _ _ _)
    (k x (hx.bound _) hx.label D' _ _ _) kl height ?_
  · rw [request_hi]
    exact mul_le_mul_of_nonneg_left (by linarith [hr.2,hw.2]) op.lo_pos.le
  · calc
      J.cap ≤ exp D * (u*B + u*g) :=
        mul_le_mul ((request_lo_le hj.1).trans (clock_bounds D' i).2)
          (by rw [request_depth]; gcongr; exact hb _) op.depth_pos.le (exp_pos _).le
      _ = u * (exp D * (B+g)) := by ring
      _ ≤ u * m.M^300 := by gcongr
  · intro d hd pitched y hy hy'
    refine ⟨good d hd pitched y hy,?_⟩
    have bg := ha.gauze qt ug hz (X.antitone_shell hd.1 hy) (w i.1)
    apply Scope.Quake.Site.glaze (bg.lat _) ug hy'.symm (by unfold layers; positivity)
    rw [Rates.span,mul_assoc,mul_left_comm _ u]
    apply mul_le_mul_of_nonneg_left _ hu.le
    apply le_trans _ dur
    gcongr
    linarith [hj.2,hour (t := t) i.1]
end OAI.NumberTheory.Langlands.LatticeModifications.Pin
