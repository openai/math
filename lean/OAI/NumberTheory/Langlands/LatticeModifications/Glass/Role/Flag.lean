module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Lag
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Sextant

/-!
# Lag ascent with one grid
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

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

open Crystal Station Plinth

variable {X : Role U r} {b : Audio f C P v} {s : Tint} {x : (X.aerial b).Frames v}
  {k : ℕ} {N : Plinth r.v k} {a : ArchFiber S I} {L L' : N.Regions}

lemma hit_mono {h t} (hot : X.hit b N s x a L t) (ht : h ≤ t)
    (sub : ∀ᶠ i in U.f, L' i ⊆ L i) :
    X.hit b N s x a L' h := by
  intro ε he
  filter_upwards [sub, hot ε he, (X.sales b s).item_mono t] with i hi e m ξ
  rintro ⟨j, l, g, p⟩
  exact (gap_mono_left (m ξ _ _ ht le_rfl) _).trans (e ξ ⟨j, l, g, hi p⟩)

lemma hit_zero : X.hit b N s x a L 0 := by
  intro ε he
  refine .of_forall fun i ξ _ => ?_
  have e : (X.play b s).item v i ξ 0 = ⊥ :=
    (X.sales b s).item_free _ _ le_rfl
  erw [e, gap_eq_zero.mpr bot_le]
  exact mul_nonneg he.le (mul_nonneg (v.width_pos i).le ((X.play b s).mass_pos i).le)

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

lemma lag_climb {z : Dance S} {η} {G : N.Grille} (live : Live f U N v.width z η G)
    (ok : S.OkLie) (visit : X.Visit N)
    {w : I → Dance S} (hw : ∀ᶠ i in U.f, w i ∈ N.cone)
    {q A} (size : Grille.Size U v.width w q A)
    {m} (hz : ∀ i, m ≤ z i)
    {h g H} (lag : ClarionLag (Fintype.card S.clock.Osc) η m g h H A)
    (far : ∀ j, X.Resides N j → ∀ n, Toothy U q n → ∃ top,
      X.hit b N s top j (G.arm w n (lag.x*lag.V)) (H+lag.V) ∧
        ∀ᶠ i in U.f, crop (v.width i * H) (top i) ≤ x i) :
    X.snug b s x (N.jobs r X.A v.width z) h := by
  refine stencil_climb lag.pos lag.dip hz
    (fun y => X.snug b s x (N.jobs r X.A v.width y)) ?_ ?_ ?_ ?_
  · rw [← bay_tower, snug_bay]
    exact fun _ _ => hit_zero
  · intro y t y' t' hot le le'
    rw [← bay_tower, snug_bay] at hot ⊢
    intro j hj
    refine hit_mono (hot j hj) le' (.of_forall ?_)
    rintro i p ⟨r, e, h⟩
    exact ⟨r, e, r.antitone_shell (add_le_add le_rfl
      (smul_le_smul_of_nonneg_left le (v.width_pos i).le)) h⟩
  · intro B t hot pos le
    rw [← bay_tower, snug_bay] at hot ⊢
    intro j hj
    have test := X.reel b N s x j visit.active visit.slots (hj.valid visit.good ok)
    exact (live.gate _ test).radial live.rise.center pos le (hot j hj)
  · intro B p lt base up lo
    have l := sub_pos.mpr lag.buffer
    have lv : H-h < lag.V := (sub_lt_self _ lag.center).trans lag.far
    let c : Course (Ax S) η B (B + (H-h)) H (H+lag.V) :=
      ⟨0, h/m, η, le_rfl, div_pos lag.center (lag.pos.trans lag.dip), lag.pos, p,
        le_add_of_nonneg_right l.le, by linarith only [lt], by linarith only [l, lv]⟩
    have bill : c.Enough A (lag.x*lag.V) :=
      ⟨lag.size, _, mul_pos lag.rate l, mul_lt_mul_of_pos_left lv lag.rate,
        within_lag l (l.trans lv) lag.rate,
        (add_assoc ..).trans_lt (add_lt_add_right lag.pay _)⟩
    have covers : Flares c G w s x :=
      fun j hj => ⟨_, _, _, size, bill, far j hj⟩
    have go := Flares.advance live hw ok visit covers base (fun i => by
      simpa only [Course.above, c, Pi.zero_apply, mul_zero, add_zero] using up i)
      (by simpa [Course.below, c] using lo)
    simp_rw [sup_eq_right.mpr (dunk_le _ _)] at go
    exact go

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
