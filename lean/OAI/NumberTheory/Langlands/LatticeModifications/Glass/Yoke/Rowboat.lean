module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Playbill
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Yoke.Share

/-!
# Ride across a split
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Yoke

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
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

open scoped Classical Ac
open Depths Role Crystal

variable {N : Stand r.v Z} {h : Theater N v}
  {X : Role U r} {b : Audio f C P v}
  {D : Program} {c : Cast Z}

variable (yoke : Yoke X Z)

local notation "wl" => yoke.c.left
local notation "wr" => yoke.c.right
local notation "li" => yoke.lmem
local notation "ri" => yoke.rmem

variable [U.CI] (m : X.Mint b N)
    (g : yoke.c.left.Mint b (yoke.left N))
    (j : yoke.c.right.Mint b (yoke.right N))
    {s t : Tint} (low : s ≤ t)

lemma convoy {z : Depth S Z} (hz : z ∈ N.cone) :
    Convoy (yoke.pairing b) (g.sail low (proj_cone li hz))
      (j.sail low (proj_cone ri hz)) (m.sail low hz) where
  cheap := yoke.duo _ _ g.toReady j.toReady (N.goodCone.toWing hz) _
  dear := yoke.duo _ _ g.toReady j.toReady (N.goodCone.toWing hz) _

lemma convoy_eq {z : Depth S Z} (hz : z ∈ N.cone) {x y}
    (hx : x ∈ (yoke.left N).cone) (hy : y ∈ (yoke.right N).cone)
    (ex : proj li z = x) (ey : proj ri z = y) :
    Convoy (yoke.pairing b) (g.sail low hx) (j.sail low hy) (m.sail low hz) := by
  subst x y
  exact yoke.convoy m g j low hz

lemma crossRide
    (nl : yoke.L.Nonempty) (ord : ∀ i ∈ yoke.L, ∀ k ∈ yoke.R, i < k)
    (w : h.Wave)
    {x : yoke.c.left.Vox b} {y : yoke.c.right.Vox b} {z : X.Vox b}
    (e : ∀ᶠ i in U.f, z i = (yoke.pairing b).raw v D.H x y i)
    (hx : Run g D (c.restrict li) (w.restrict li) low x)
    (hy : Run j D (c.restrict ri) (w.restrict ri) low y) :
    Run m D c w low z := by

  obtain ⟨⟨u, rx⟩, _, ex, ax, hx⟩ := hx
  obtain ⟨⟨u', ry⟩, _, ey, ay, hy⟩ := hy
  have fee : (Z.card : ℝ)*D.P = (yoke.L.card : ℝ)*D.P + (yoke.R.card : ℝ)*D.P := by
    rw [← add_mul, ← Nat.cast_add, ← Finset.card_union_of_disjoint yoke.dis, yoke.eq]
  have conv := yoke.convoy m g j low h.center
  unfold Run
  rw [fee]
  refine ⟨⟨u*u', ?_⟩, _, ((yoke.pairing b).shows_raw rx ry ex ey).congr (e.mono fun _ => Eq.symm),
    Landed.cross _ D.Hpos.le conv ax ay, ?_⟩
  · filter_upwards [(yoke.pairing b).raw_rated rx ry, e] with i hi ei
    rwa [ei]
  intro ρ play p a b bill
  obtain ⟨payment, l, r⟩ := bill.splice li ri nl ord
  refine Ride.concat _ (x := g.crossing (h.restrict li) low)
    (y := j.crossing (h.restrict ri) low) (z := m.crossing h low) D.Hpos.le (mul_nonneg (Nat.cast_nonneg _) D.Ppos.le)
    p.price_bound conv ?_ ?_ bill.start l.stop le_rfl bill.stop ax ay
    (hx (play.restrict li) (p.restrict li) l) (hy (play.restrict ri) (p.restrict ri) r)
  · intro i hi
    have k := (stop_mem _).mp hi
    refine ⟨(stop_mem _).mpr (li k), ?_⟩
    have away := jog_away (h.restrict ri).step (h.restrict ri).z i
      (Finset.disjoint_left.mp yoke.dis k)
    change proj ri (jog h.step h.z i) = _ at away
    exact yoke.convoy_eq m g j low (h.jog i)
      ((h.restrict li).jog i) (h.restrict ri).center rfl away

  · intro i hi
    have k := (stop_mem _).mp hi
    refine ⟨(stop_mem _).mpr (ri k), ?_⟩
    have away := jog_away (h.restrict li).step (h.restrict li).z i
      (Finset.disjoint_left.mp yoke.dis.symm k)
    change proj li (jog h.step h.z i) = _ at away
    exact yoke.convoy_eq m g j low (h.jog i)
      (h.restrict li).center ((h.restrict ri).jog i) away rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Yoke
