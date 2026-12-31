module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Cleave.Syllable
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Nearer

/-!
# Paying at matching points
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Cleave

open CategoryTheory.Langlands


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

open Role

variable {X : Role U r} {s : Cleave X} {b : Audio f C P v}
  {n : ℕ} {ray : Distance S I}
  {T : s.left.Tag b N} {W : s.right.Tag b N} {Z' : X.Tag b N} {h : ℝ}

def twine (s : Cleave X) (h : ℝ) (T : s.left.Tag b N) (W : s.right.Tag b N) :
    X.Tag b N :=
  fun i m => s.chime b h (T i m) (W i m)

lemma pays {t z u : Tint} (g : s.Round b k t z u) (hh : 0 ≤ h)
    (hx : Earns g.x t h n ray T)
    (hy : Offered g.y z h n ray W)
    (hr : CoveredRate h n W) :
    Earns g.e u h n ray (s.twine h T W) := by
  obtain ⟨q, hq, qr⟩ := hr
  obtain ⟨p, hp, pr⟩ := bead_rate (N := N) s.left b g.x t hh
  intro ε he
  obtain ⟨α, ha, hx⟩ := hx _ (div_pos he (zero_lt_one.trans_le hq))
  obtain ⟨δ, hd, hy⟩ := hy _ (div_pos ha (zero_lt_one.trans_le hp))
  refine ⟨δ, hd, ?_⟩
  filter_upwards [v.wide h, qr, pr, hx, hy] with i wide qr pr hx hy m hm
  rw [s.buck, s.cent]
  refine Grant.cross _ (v.W_pos i).le (v.width_pos i).le (cent_pos ..).le (cent_pos ..).le
    (buck_pos ..).le hp hq hd.le ha.le (qr m hm) ?_ (hx m hm) ?_
  · intro x hx
    obtain ⟨_, _, _, _, rfl⟩ := Set.mem_iUnion₂.mp hx
    apply pr
  · intro a ha
    obtain ⟨x, hx, ha⟩ := Set.mem_iUnion₂.mp ha
    exact ⟨_, hy m hm x hx, fun y hy => Set.mem_iUnion₂.mpr
      ⟨x, hx, g.dots hh wide m x ha hy⟩⟩

def Twines (s : Cleave X) (h : ℝ) (n : ℕ) (T : s.left.Tag b N)
    (W : s.right.Tag b N) (Z' : X.Tag b N) :=
  On N U n fun i m => Z' i m = s.twine h T W i m

lemma Twines.cover (w : s.Twines h n T W Z')
    (hx : CoveredRate h n T) (hy : CoveredRate h n W) :
    CoveredRate h n Z' := by
  obtain ⟨p, hp, hr⟩ := hx
  obtain ⟨q, hq, hq'⟩ := hy
  refine ⟨p*q, one_le_mul_of_one_le_of_one_le hp hq, ?_⟩
  unfold Twines at w
  filter_upwards [w, hr, hq'] with i w hr hq m hm
  rw [w m hm, s.buck, mul_mul_mul_comm p q]
  exact (hr m hm).enamel _ (v.W_pos i).le (hq m hm)

lemma twine_stays (hx : Stays h n T) (hy : Stays h n W) :
    Stays h n (s.twine h T W) := by
  unfold Stays at *
  filter_upwards [hx, hy] with i hx hy m hm
  exact enamel_killed _ (v.W_pos i).le (hx m hm) (hy m hm)

lemma Twines.nearer (w : s.Twines h n T W Z') {W' : s.right.Tag b N}
    (hx : CoveredRate h n T) (hy : Stays h n W) (hy' : Stays h n W')
    (a : Nearer n W W') :
    Nearer n Z' (s.twine h T W') := by
  obtain ⟨p, hp, hr⟩ := hx
  intro ε he
  have pp := zero_lt_one.trans_le hp
  unfold Twines at w
  unfold Stays at hy hy'
  filter_upwards [w, hr, hy, hy', a _ (div_pos he pp)] with i w hr hy hy' ha m hm
  rw [w m hm, s.buck]
  refine (gap_enamel_right _ (v.W_pos i).le (hr m hm).killed (hy m hm) (hy' m hm)).trans ?_
  refine (mul_le_mul (hr m hm).le (ha m hm) (gap_nonneg ..) (hr m hm).nonneg).trans ?_
  exact le_of_eq (by field_simp)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Cleave
