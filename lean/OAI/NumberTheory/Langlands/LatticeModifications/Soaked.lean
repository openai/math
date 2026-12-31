module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleck.Soaked.Soak
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Roof
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Fleck
public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor
public import OAI.NumberTheory.Langlands.LatticeModifications.Hatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Strict
import OAI.NumberTheory.Langlands.LatticeModifications.Lease.LintelEdge

/-!
# From an endorsed fee to lease box containment

At the level of sparse-site pressure surfaces. Ingredient of shallow box
comparison, used also to endorse arithmetic point charges in geometry.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {r : Station I l y} {A : Badges} {j : ℕ}
  {P : Province l} {e : P.O.Fee}

/-- Sky fee read by poses. The slot should be present. -/
def Province.claim (P : Province l) (r : Station I l y) (U : UFrame I)
    (A : Badges) (j : ℕ) (e : P.O.Fee) (x : U.Sky (r.poses A)) : ℝ :=
  limUnder x.f fun z => e (P.loc j z.2)

lemma Province.tendsto_claim {d : ℝ} (h : ∀ s, e s ∈ Set.Icc 0 d)
    (j) (x : U.Sky (r.poses A)) :
    Tendsto (fun z => e (P.loc j z.2)) x.f (𝓝 (P.claim r U A j e x)) := by
  let f (z : Σ i, r.poses A i) : Set.Icc 0 d := ⟨_, h (P.loc j z.2)⟩
  have ht : Tendsto (fun z => e (P.loc j z.2)) x.f (𝓝 (x.read f).val) :=
    (continuous_subtype_val.tendsto _).comp (x.tendsto_read f)
  rwa [claim, ht.limUnder_eq]

variable [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {c : Capsule C (r.poses A)}

def Station.Prismatic (r : Station I l y) (U : UFrame I) (A : Badges)
    (c : Capsule C (r.poses A)) : Prop :=
  ∀ᶠ i in U.f, ∀ (X : r.poses A i) (w : l.Window), w.1 = 1 →
    c.cut i (X.reframe w) = c.cut i X

lemma Station.prismatic [ShellAPI] (hk : l.Kinematics) (hd : l.Detection)
    (h : r.Valid U A)
    {K : LabelKit} {R : RateAtlas K} {D : ∀ i, Vox R p (C i)} (hD : ∀ i, (D i).choir.Valid)
    (q b) :
    r.Prismatic U A (r.capsule D q b A) :=
  h.keeps_strict.mono fun i hi X _ hw => Station.cut_reframe hk hd hw (hD i) _ _ _ i X hi

variable [Serre.Available.{0}] {hc : c.Valid U} {v : Viewport U}

namespace Fleck.Soaked

variable {f : Fleck r.v j} (soak : f.Soaked U P e) (pr : r.Prismatic U A c)
  (roof : (r.lease A f c).Roof hc v) (hw : v.width = 1) (hj : j ∈ A.slots)
  {a d : ℝ} (ha : 0 < a) (bounds : ∀ s, e s ∈ Set.Icc 0 d)

omit [GenericKit] [Serre.Available] in
private lemma scaled {α : Type*} {e : α → ℝ} (ha : 0 < a)
    (bounds : ∀ s, e s ∈ Set.Icc 0 d) (s) :
    (a • e) s ∈ Set.Icc 0 (a*d) :=
  ⟨mul_nonneg ha.le (bounds s).1,mul_le_mul_of_nonneg_left (bounds s).2 ha.le⟩

include soak pr roof hw hj ha bounds

lemma covers :
    (c.book hc v).book.surface.Covers ((r.lease A f c).box hc v d a)
      (r.Home U A) (P.claim r U A j (a • e)) := by
  intro x hx
  obtain ⟨n,hn⟩ := Station.mem_home.mp hx
  have hs := scaled ha bounds
  have h := P.tendsto_claim hs j x
  refine roof.charges ha (le_of_tendsto_of_tendsto' h tendsto_const_nhds (fun _ => (hs _).2)) ?_
  intro t ht hlt
  filter_upwards [h.eventually (lt_mem_nhds hlt), hn, x.tendsto.eventually pr,
    x.tendsto.eventually soak] with z hz hz' pr' soak'
  change a * t < a * e (P.loc j z.2) at hz
  rw [P.loc_mem _ hj, mul_lt_mul_iff_right₀ ha] at hz
  obtain ⟨w,h1,hw'⟩ := soak' _ _ ht hz
  rw [hw,Pi.one_apply, one_mul]
  exact ⟨z.2.reframe w,⟨⟨hj,hw'⟩,hz'.1.inside⟩,pr' _ _ h1⟩

lemma env_le :
    (c.book hc v).book.surface.env (r.Home U A) (P.claim r U A j (a • e)) ≤
      (r.lease A f c).box hc v d a := by
  unfold Surface.env
  split
  next h => exact h.choose_spec.le (soak.covers pr roof hw hj ha bounds)
  next => exact bot_le

end Fleck.Soaked
end OAI.NumberTheory.Langlands.LatticeModifications
