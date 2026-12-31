module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.PearlCut
public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Chimes

/-!
# Sampling along a plate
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
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]

open Aerial
open scoped Classical

variable {L : I → Type} [∀ i, Fintype (L i)]

structure Bells (X : Role U r) (L : I → Type)
    (T : Set (Σ i, X.sites i)) where
  dust (i) : Finset (L i)
  x (i) : L i → X.sites i
  tier : ∃ n, ∀ᶠ i in U.f, ∀ j, (x i j).Tier n
  live : ∀ᶠ i in U.f, ∀ j ∉ dust i, ∀ d : Badge → Offset S.n F,
    (∀ a ∈ X.A, d a ∈ (S.chartAt (r.x a).style).cube (r.sideLen i a)) →
        (⟨i, {x i j with offset := d}⟩ : Σ i, X.sites i) ∈ T

namespace Bells

variable {X : Role U r} {b : Audio f C P v} {s : Tint} {o : X.Pearls f s}
  {T} (B : X.Bells L T)

def roll (g : X.Jewelry b s o) (h : ℝ) : (X.aerial b).Strips v L :=
  fun i j => g.peel h i (B.x i j)

abbrev tape (g : X.Jewelry b s o) (h : ℝ) : (X.aerial b).Frames v :=
  Aerial.roll (B.roll g h)

def tone (o : X.Pearls f s) (n : ℕ) (i) : Finset (X.sites i) :=
  (((B.dust i)ᶜ) ×ˢ (o.dots n i)).image (fun p => {B.x i p.1 with offset := p.2})

variable {h z : ℝ}
  (a : Sample U L (X.cash b s) (X.aerial b).unit B.dust z)

include a

omit [Serre.Available] in
lemma stickers (g : X.Jewelry b s o) (hh : 0 ≤ h) :
    Stickers (X.cash b s) B.dust h z 1 (B.roll g h) := by
  obtain ⟨n, hn⟩ := B.tier
  refine ⟨a, fun c hc => ?_⟩
  filter_upwards [hn, g.fee hh n hc] with i t e j
  exact e _ (t j)

omit [Serre.Available] in
lemma ok (n : ℕ) : (X.play b s).ListOK U T (B.tone o n) where
  sub := by
    filter_upwards [B.live, o.mem n] with i hi m x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact hi p.1 (Finset.mem_compl.mp (Finset.mem_product.mp hp).1) _
      (m _ (Finset.mem_product.mp hp).2)
  card := by
    obtain ⟨k, hk⟩ := o.count n
    refine ⟨k*z + 1, ?_⟩
    filter_upwards [hk, (a.cost.const_mul k).eventually
      (ge_mem_nhds (lt_add_one _))] with i hc hp
    rw [← mul_div_assoc, div_le_iff₀ ((X.aerial b).unit_pos i), cash_eq] at hp
    have c : (B.tone o n i).card ≤ Fintype.card (L i) * (o.dots n i).card :=
      Finset.card_image_le.trans (by rw [Finset.card_product]; gcongr; exact Finset.card_le_univ _)
    change _ ≤ k * X.grid f i at hc
    have e := (Nat.cast_le (α := ℝ)).mpr c
    rw [Nat.cast_mul] at e
    refine le_trans ?_ hp
    exact (mul_le_mul_of_nonneg_right (e.trans (mul_le_mul_of_nonneg_left hc
      (Nat.cast_nonneg _))) ((X.play b s).mass_pos _).le).trans_eq (by ring)

lemma chimes (g : X.Jewelry b s o) (hh : 0 ≤ h) :
    (X.play b s).Chimes v T h (Set.range (B.tone o))
      (((X.aerial b).sound v).capture (B.tape g h)) where
  ok := by rintro _ ⟨_, rfl⟩; exact B.ok a _
  approx ε he := by
    have l : Tendsto (fun m : ℕ => (m+1:ℝ)⁻¹*h*z) atTop (𝓝 0) := by
      simpa using ((tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
        |>.mul_const h |>.mul_const z)
    obtain ⟨m, hm⟩ := (l.eventually (gt_mem_nhds he)).exists
    obtain ⟨p, q⟩ := (B.ok (o := o) a m).quote (X.play_valid _ _) v h
    refine ⟨_, Set.mem_range_self _, p, q,
      ((B.stickers a g hh).misses q.shows ?_ ?_).trans_lt hm⟩
    · positivity
    obtain ⟨n, hn⟩ := B.tier
    filter_upwards [hn, g.docks hh m n] with i hi dock j hj
    refine (gap_anti_right ?_ _).trans (dock _ (hi j))
    refine Finset.sup_le fun d hd => Finset.le_sup
      (f := fun x => (X.play b s).item v i x h)
      (s := B.tone o m i) ?_
    exact Finset.mem_image.mpr
      ⟨(j, d), Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hj, hd⟩, rfl⟩

end Bells

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
