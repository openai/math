module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Wax

/-!
# A lamp extends the tag up the ray
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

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

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

namespace Role

variable {X : Role U r} {b : Audio f C P v}
  (e : Plays X.A k) (a : Badge) (s : Tint) (H E : ℝ)

/-- A lamp on this pass. -/
structure Lamp (i : I) (m : Pass N i) (tag : X.Tile b i)
    (far : S.clock.Osc → ℝ) (δ : ℝ) where
  top : X.Tile b i
  stop : Killed (v.width i * E) top.obj
  high : crop (v.width i * H) top ≤ tag
  covers (x) : x ∈ m.band far → ∀ d, OnRim r X.A a i d →
    gap (X.bead b e s E m x d) top ≤ δ * (v.width i * X.cent b i)

def Lamps (n : ℕ) (far : Distance S I) (T : X.Tag b N) (δ : ℝ) :=
  On N U n fun i m => Nonempty (Lamp e a s H E i m (T i m) (far i) δ)

lemma Lamps.mono {e a s H E} {n : ℕ} {far} {T : X.Tag b N} {δ ε}
    (h : Lamps e a s H E n far T δ) (de : δ ≤ ε) :
    Lamps e a s H E n far T ε := by
  unfold Lamps at *
  filter_upwards [h] with i hi m hm
  obtain ⟨⟨x, hs, ht, hc⟩⟩ := hi m hm
  refine ⟨x, hs, ht, fun y hy d hd => (hc y hy d hd).trans ?_⟩
  exact mul_le_mul_of_nonneg_right de (mul_nonneg (v.width_pos i).le (cent_pos ..).le)

end Role

namespace Cleave

open Role

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))]
variable {X : Role U r} {s : Cleave X} {b : Audio f C P v}
  {n : ℕ} {far : Distance S I} {H E : ℝ}

/-- Adding a passive letter to the lamp. -/
lemma lamps {t z u : Tint} (g : s.Round b k t z u)
    (hh : 0 ≤ H) (he : H ≤ E)
    (ε : ℝ) (hp : 0 < ε) :
    ∃ δ > 0,
      ∀ {w : Wax s.right b N}, Burns w g.y z E n far →
      ∀ {T W} {Z' : X.Tag b N}, s.Twines H n T W Z' →
      Stays H n T → Still w H n W →
      Lamps g.x a t H E n far T δ →
      Lamps g.e a u H E n far Z' ε := by
  have ep := hh.trans he
  obtain ⟨p, cp, pr⟩ := bead_rate (N := N) s.left b g.x t ep
  obtain ⟨q, cq, qr⟩ := bead_rate (N := N) s.right b g.y z ep
  let δ := (ε/2)/q
  let η := (ε/2)/p
  have pp : 0 < p := zero_lt_one.trans_le cp
  have qp : 0 < q := zero_lt_one.trans_le cq
  have dp : 0 < δ := by unfold δ; positivity
  have ip : 0 < η := by unfold η; positivity
  have eq : δ*q + p*η = ε := by unfold δ η; field_simp; ring
  refine ⟨δ, dp, ?_⟩
  intro w hy T W Z tw hx sw hl
  have hE := (sw.stone _ ep).stays
  have hW := sw.cheap.stays
  unfold Lamps at hl ⊢
  unfold Stays at hx hW hE
  unfold Twines at tw
  filter_upwards [tw, hx, hW, hl, hy.wax _ ip, sw.kept, hE,
    v.wide E, pr, qr] with i tw hx hW hl hv kept hE wide pr qr m hm
  obtain ⟨x⟩ := hl m hm
  have wk := hE m hm
  have vp := (v.width_pos i).le
  refine ⟨s.chime b E x.top (w.rub E i m),
    enamel_killed _ (v.W_pos i).le x.stop wk, ?_, ?_⟩
  · rw [tw m hm]
    refine (crop_enamel_gen _ (mul_nonneg vp hh)
      (mul_le_mul_of_nonneg_left he vp) wide x.stop _).le.trans ?_
    exact enamel_le _ (hx m hm) (hW m hm) x.high (kept m hm)
  · intro y ym d hd
    rw [← g.bead ep wide _ _ d d _ (fun _ _ => rfl) (fun _ _ => rfl), s.cent]
    specialize pr m y d
    specialize qr m y d
    have h₁ := x.covers y ym d ⟨fun j hj => hd.1 j (s.cat.left hj), hd.2⟩
    have h₂ := hv m hm y ym d (fun j hj => hd.1 j (s.cat.right hj))
    refine (gap_enamel _ (v.W_pos i).le pr.killed qr.killed x.stop wk).trans ?_
    refine (add_le_add
      (mul_le_mul h₁ qr.le (rate_nonneg _) ((gap_nonneg ..).trans h₁))
      (mul_le_mul pr.le h₂ (gap_nonneg ..) pr.nonneg)).trans ?_
    rw [← eq]
    exact le_of_eq (by ring)

end Cleave

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
