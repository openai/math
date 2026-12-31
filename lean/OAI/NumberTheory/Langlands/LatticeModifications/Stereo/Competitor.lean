module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Campaign

/-!
# Uniqueness against a competitor after sampling
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Filter _root_.Topology

section

variable {I J : Type} {U : UFrame I} {V : UFrame J} {L : I → Type} {r : ℝ}

lemma Cost.comp {x : I → ℝ} {f : J → I} (h : Cost U.f x r) (w : Tendsto f V.f U.f) :
    Cost V.f (x ∘ f) r := by
  obtain ⟨_, t, e⟩ := h
  exact ⟨_, t.comp w, w.eventually e⟩

abbrev Cameras.comp (c : Cameras L) (f : J → I) :
    Cameras (fun j => L (f j)) := fun j => c (f j)

namespace Cameras

open Almanac

variable [∀ i, Lattice (L i)] [∀ i, OrderBot (L i)] [∀ i, Ranked (L i)]

variable {c : Cameras L} {T : Tariff U L} {m : ℝ}

lemma compete {f : J → I} (h : c.Well T m) (w : Tendsto f V.f U.f)
    {k : (c.comp f).Target} (b : (c.comp f).Buys V k (r * m))
    {p P} (tracks : T.Tracks p P)
    (t : (c.comp f).Miss V k (fun j => p (f j)) 0) :
    Charge V.f k (fun j => c.shoot p (f j)) ((r - rk P) * m) := by
  have z := ((Cost.twice t).add b).sub ((h.scale tracks.tendsto_rk).comp w)
  rw [mul_zero, zero_add, ← sub_mul] at z
  exact z.smaller ((w.eventually h.good).mono fun _ g => g.shot ..)

end Cameras
end

namespace Cameras

open Almanac

variable {I J : Type} {U : UFrame I} {V : UFrame J} {L : I → Type}
    [∀ i, Lattice (L i)] [∀ i, OrderBot (L i)] [∀ i, Ranked (L i)]
    {c : Cameras L} {T : Tariff U L} {m r : ℝ}

lemma compare [U.CI] {f : J → I} (h : c.Well T m) (w : Tendsto f V.f U.f)
    {k : c.Target} {u : (c.comp f).Target}
    (b : c.Buys U k (r * m)) (b' : (c.comp f).Buys V u (r * m))
    {D : Type*} {p : D → ∀ i, L i} {P : D → T.Space}
    (tracks : ∀ d, T.Tracks (p d) (P d)) (e : Stores P r)
    (x : ∀ d, c.Miss U k (p d) 0)
    (x' : ∀ d, (c.comp f).Miss V u (fun j => p d (f j)) 0) :
    Charge V.f (fun j => k (f j)) u (2 * (r - rk (store P)) * m) := by
  let T' : Tariff V (fun j => L (f j)) :=
    ⟨T.fee ∘ f, w.eventually T.nonneg, fun j => T.base _⟩
  have h' : (c.comp f).Well T' m :=
    ⟨h.nonneg, w.eventually h.fee, w.eventually h.good, h.scalar.comp w⟩
  refine Cost.of_limit (((tendsto_const_nhds.sub
    (continuous_rk.tendsto _ |>.comp e.tends)).const_mul _).mul_const _) ?_
  apply Eventually.of_forall
  intro s
  have t := Tariff.Tracks.finset_sup (s := s) (fun d _ => tracks d)
  have a := compete h w b' t (h'.span _ x' s)
  have b1 := compete h w (k := fun j => k (f j)) (Cost.comp b w)
    t (Cost.comp (h.span _ x s) w)
  rw [two_mul, add_mul]
  exact b1.trans a.symm

end Cameras

open Anchor Almanac Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
variable [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type}
variable {T : I → Terrain l (fun _ => a)} {s : I → Shipment}

variable {W : I → ℝ} {J : Type}

structure Competitor (P : Placard o b T s) (U : UFrame I) (μ m : ℝ) (c : Scene o S s W)
    (V : UFrame J) (f : J → I) (u : Plaque S → (c.comp f).Target) : Prop where
  gross (Ω) : (c.comp f).Buys V (u Ω) (budget μ Ω * m)
  test (Ω d) : Banner.Plaint.Good d U Ω →
    (c.comp f).Miss V (u Ω) (fun j => P.saleW W d (f j)) 0
  split (Ω) (p : Finpartition Ω) : Charge V.f (u Ω) (p.parts.inf u) 0

variable {U : UFrame I} [U.CI] {P : Placard o b T s} {μ m : ℝ} {c : Scene o S s W}
  {k : Plaque S → c.Target} {V : UFrame J} {f : J → I}
  {u : Plaque S → (c.comp f).Target}

lemma Campaign.victory (h : Campaign P U μ m c k) (hw : Tendsto W U.f atTop)
    (r : P.Redeemed U μ) (w : Tendsto f V.f U.f)
    (g : Competitor P U μ m c V f u) (Ω) : Charge V.f (fun j => k Ω (f j)) (u Ω) 0 := by
  have d := r.invests.deploys (hw.eventually (eventually_gt_atTop 0))
  have cell (B) : Charge V.f (fun j => k B (f j)) (u B)
      (2 * (budget μ B - rk (P.giftW U W B)) * m) :=
    Cameras.compare h.well w (h.gross B) (g.gross B)
      (fun x => d.tracks x.property) (d B).stores
      (fun x => h.test B _ x.property) (fun x => g.test B _ x.property)
  refine Cost.of_ev fun ε e => ?_
  have m0 := h.well.nonneg
  have m1 : 0 < m + 1 := by positivity
  let δ := ε / 2 / (m + 1)
  have eδ : 0 < δ := by unfold δ; positivity
  obtain ⟨p, b⟩ := ((r.long _ hw).rich Ω δ eδ).exists
  have h0 : Charge V.f (fun j => k Ω (f j))
      (p.parts.inf fun b j => k b (f j)) 0 := by
    rw [show (p.parts.inf fun b j => k b (f j)) = (fun j => p.parts.inf k (f j)) from by
      funext j; rw [Finset.inf_apply, Finset.inf_apply]]
    exact Cost.comp (h.split Ω p) w
  apply Cost.ev ((h0.trans (Charge.infs (fun b _ => cell b))).trans (g.split Ω p).symm)
  rw [add_zero, zero_add, ← Finset.sum_mul, ← Finset.mul_sum]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left b.le (by positivity)) m0) ?_
  have z : δ * (m + 1) = ε / 2 := div_mul_cancel₀ _ m1.ne'
  linarith only [z, eδ]

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
