module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Menu
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Stencil

/-!
Constructing paired stencils from menus.

A single probe sees an inner box but is allowed some spill outside:
within the plateaux supplied by the outer box, and after reframing.
Here we prove this pointwise geometry; a later step pays for the spill.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dispatch
open Custodian

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {q : Nat.Primes}
  {l : S.Scope q} {s : Spire l}

abbrev Probe (s : Spire l) := Stencil s.q.Pair s.q.Pair

/-- Native orientation: 'west' test on the first coordinate,
'east' test on the second. -/
def asks (t : Probe s) : s.Pair → ℝ := t.req Prod.fst Prod.snd

lemma asks_apply (t : Probe s) (x : s.Pair) :
    asks t x = max 0 (t.west x.1 + t.east x.2 - t.off) := rfl

lemma asks_zero : asks (0 : Probe s) = 0 := Stencil.req_zero ..

variable (G : s.q.Pair → s.q.Pair → Prop)
  (salt : (s.q.Pair → ℝ) → Prop) (c : s.Pair → ℝ)

/-- A good probe is backed by some joint box plateau at positive depth.
We don't require permission to move unless the request is positive. -/
structure Paid (t : Probe s) : Prop where
  west : salt t.west
  east : salt t.east
  off : 0 ≤ t.off
  small : SmallFee (asks t)
  spill : asks t = 0 ∨
    ∃ B : Box s, 0 < B.a ∧ ∀ x, 0 < asks t x → ∃ y ∈ B.tube B.a,
      G x.1 y.1 ∧ G x.2 y.2 ∧ asks t x ≤ c y

namespace Paid
variable {G salt c}

lemma zero (hs : salt 0) : Paid G salt c 0 :=
  ⟨hs,hs,le_rfl,by rw [asks_zero]; exact .zero, .inl asks_zero⟩

private def fire (j k : Spot s.q) (p : ℝ) : Probe s :=
  ⟨j.fee,k.fee,j.top+k.top-p⟩

private lemma ready {B : Box s} (ha : 0 < B.a) (h : ∀ y ∈ B.tube B.a, B.p ≤ c y)
    (hp : 0 < B.p) {j k : Spot s.q} (hj : j.InFocus G salt B.left B.a B.p)
    (hk : k.InFocus G salt B.right B.a B.p) : Paid G salt c (fire j k B.p) := by
  have cheap x : asks (fire j k B.p) x ≤ B.p := by
    rw [asks_apply]
    dsimp only [fire]
    exact max_le hp.le (by linarith only [hj.bound x.1,hk.bound x.2])
  refine ⟨hj.salty,hk.salty, ?_, ⟨fun x => le_max_left ..,_,hp.le,cheap⟩,
    .inr ⟨B,ha, ?_⟩⟩
  · dsimp only [fire]; linarith only [hp,hj.high,hk.high]
  · intro x hx
    rw [asks_apply,lt_max_iff] at hx
    have e := hx.resolve_left (lt_irrefl _)
    dsimp only [fire] at e
    obtain ⟨y,my,gy⟩ := hj.spot x.1 (by linarith only [e,hk.bound x.2])
    obtain ⟨z,mz,gz⟩ := hk.spot x.2 (by linarith only [e,hj.bound x.1])
    exact ⟨(y,z),⟨my,mz⟩,gy,gz,(cheap _).trans (h _ ⟨my,mz⟩)⟩

lemma bake_one (hm : Menu s.q G salt) {B : Box s} (ha : 0 < B.a) (hb : B.a < B.b)
    (h : ∀ y ∈ B.tube B.a, B.p ≤ c y) :
    ∃ L : Finset (Probe s), (∀ t ∈ L, Paid G salt c t) ∧
      ∀ y ∈ B.tube B.b, ∃ t ∈ L, B.p ≤ asks t y := by
  classical
  by_cases hp : 0 < B.p
  · obtain ⟨J,hJ,gJ⟩ := hm.probe B.left ha hb hp
    obtain ⟨K,hK,gK⟩ := hm.probe B.right ha hb hp
    use (J ×ˢ K).image (fun x => fire x.1 x.2 B.p)
    constructor
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hj,hk⟩ := Finset.mem_product.mp hx
      exact ready ha h hp (hJ _ hj) (hK _ hk)
    · intro y hy
      obtain ⟨j,hj,ej⟩ := gJ _ hy.1
      obtain ⟨k,hk,ek⟩ := gK _ hy.2
      use fire j k B.p, Finset.mem_image.mpr ⟨(j,k), Finset.mem_product.mpr ⟨hj,hk⟩, rfl⟩
      rw [asks_apply]
      dsimp only [fire]
      rw [ej,ek,sub_sub_cancel]
      exact le_max_right ..
  · use {0}
    simp only [Finset.mem_singleton, forall_eq, exists_eq_left, asks_zero]
    exact ⟨.zero hm.zero, fun _ _ => le_of_not_gt hp⟩

theorem bake (hm : Menu s.q G salt) (L : Finset (Box s))
    (h : ∀ B ∈ L, 0 < B.a ∧ B.a < B.b ∧ ∀ y ∈ B.tube B.a, B.p ≤ c y) :
    ∃ M : Finset (Probe s), 0 ∈ M ∧ (∀ t ∈ M, Paid G salt c t) ∧
      ∀ B ∈ L, ∀ y ∈ B.tube B.b, ∃ t ∈ M, B.p ≤ asks t y := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    use {0}
    simpa using (zero (G := G) (c := c) hm.zero)
  | @insert B L _ ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨M,h0,hM,gM⟩ := ih h.2
    obtain ⟨N,hN,gN⟩ := bake_one hm h.1.1 h.1.2.1 h.1.2.2
    refine ⟨N ∪ M, Finset.mem_union_right _ h0, ?_, ?_⟩
    · intro t ht
      exact (Finset.mem_union.mp ht).elim (hN _) (hM _)
    · intro B' hB y hy
      rcases Finset.mem_insert.mp hB with rfl | hB
      · obtain ⟨t,ht,c⟩ := gN _ hy; exact ⟨_,Finset.mem_union_left _ ht,c⟩
      · obtain ⟨t,ht,c⟩ := gM _ hB _ hy; exact ⟨_,Finset.mem_union_right _ ht,c⟩

end Paid
end OAI.NumberTheory.Langlands.LatticeModifications.Dispatch
