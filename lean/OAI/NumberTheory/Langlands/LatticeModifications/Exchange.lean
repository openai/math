module

public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.Cargo.Manifest
public import OAI.NumberTheory.Langlands.LatticeModifications.Hum
public import OAI.NumberTheory.Langlands.LatticeModifications.OrthoTint
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous

import OAI.NumberTheory.Langlands.LatticeModifications.Drum.DrumRank

/-!
# Exchange between score cards with an added note
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open scoped Ac
open Filter Rates _root_.Topology

universe u

section
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C]

def Vox.Doublet (D : Vox R p C) :=
  ∀ (a b : Lab K), ∃ e : IsoA (D.wire a ⊗ₒ D.wire b) (D.wire (a.prod b)),
    ∀ (x : D.cuts a) (y : D.cuts b), D.weave.mul x y = ((gen C).map e.hom).push (x.tensor y)

lemma Fleet.Rigorous.doublet [VelocityKit.{0}] {f : Fleet R p} (hf : f.Rigorous)
    {D : Vox R p C} (hd : f.has D) : D.Doublet := by
  obtain ⟨v,rfl,_⟩ := hf.represented hd
  intro a b
  refine ⟨v.rep.tensIso a b, fun x y => ?_⟩
  change v.rep.fiber.sub.mul x y = _
  rw [KitRep.sub_mul, KitRep.fiber_tensIso]
  rfl

end

namespace Drum

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u}
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, SemTensor (C i)]
  [∀ i, LocalCore (C i)] [∀ i, TailTensor (C i)]
  {Z : Finset ℕ} {U : UFrame I} {f : Fleet R p}
  {D : ∀ i, Vox R p (C i)}
  {r : Station I l y} {A : Badges} {B : Stand r.v Z} {d : Drum S I} {β : I → ℝ}
  {q : Gears} {P : Reserve}


variable (d r D q P A) {ι : Type}

def consignment (t : d.Tape A) (s : ι → Badge → ℝ) :
    (d.capsule r D q P A t).aerial.Cargo (r.poses A) ι where
  cut i j := (d.dyed r D q P A t (s j)).cut i
  mass j := (d.dyed r D q P A t (s j)).mass
  pos j := (d.dyed r D q P A t (s j)).mass_pos


variable {d r D q P A} {v : Viewport U} {k : Z} {n : d.Note A}

omit [∀ i, SemTensor (C i)] [∀ i, LocalCore (C i)] [∀ i, TailTensor (C i)] in
lemma consignment_ok (n : d.Note A) (t : d.Tape A) (s : ι → Badge → ℝ)
    (j : ι) (E : Set (Σ i, r.poses A i)) (l : ∀ i, Finset (r.poses A i)) :
    ((d.consignment D r A q P t s).cap j).ListOK U E l ↔
      ((d.consignment D r A q P (n :: t) s).cap j).ListOK U E l := by
  let x := (d.consignment D r A q P t s).cap j
  let y := (d.consignment D r A q P (n :: t) s).cap j
  have same (i) (a b : ℝ) : a * y.mass i ≤ b * y.unit i ↔ a * x.mass i ≤ b * x.unit i := by
    change a * ((d.micro r i).tail * x.mass i) ≤ b * ((d.micro r i).tail * x.unit i) ↔ _
    rw [mul_left_comm a, mul_left_comm b, mul_le_mul_iff_right₀ (by positivity)]
  constructor
  · rintro ⟨⟨b,h⟩,hh⟩
    exact ⟨⟨b,h.mono fun _ hi => (same ..).mpr hi⟩,hh⟩
  · rintro ⟨⟨b,h⟩,hh⟩
    exact ⟨⟨b,h.mono fun _ hi => (same ..).mp hi⟩,hh⟩

variable [Fintype ι]
  {zone : Set (S.Pegboard Z → ℝ)} {fee : (S.Pegboard Z → ℝ) → ℝ}


lemma exchange (hp : d.Hums U r D A B k v.width n zone fee)
    (hd : ∀ i, (D i).Doublet) (hl : BigMicro U (d.micro r))
    (t : d.Tape A) (s : ι → Badge → ℝ)
    (z : ι → S.Pegboard Z → ℝ) (hz : ∀ j, z j ∈ zone) (hf : ∀ j, 0 ≤ fee (z j))
    (h : ι → ℝ) :
    ∃ radius : I → ℝ, (∀ i, 0 < radius i) ∧
      (d.consignment D r A q P t s).Test (d.consignment D r A q P (n :: t) s)
        v (fun j => B.arrived r A k v.width (z j) radius) (h - fee ∘ z) h := by
  obtain ⟨little,hlit,hp⟩ := hp
  refine ⟨little,hlit,fun i => (d.micro r i).leafTail 0,fun i => by positivity,
    ?_, ?_⟩
  · refine (mills hl).congr' (.of_forall fun i => ?_)
    let u := (d.capsule r D q P A t).unit i
    change _ = _ * u / ((d.micro r i).tail * u)
    rw [mul_div_mul_right _ _ (show (d.capsule r D q P A t).unit i ≠ 0 from
      ((d.capsule r D q P A t).unit_pos i).ne')]
  intro ε he
  obtain ⟨M,hm⟩ := (Set.finite_range h).bddAbove
  have hw : 0 < max M 1 := by positivity
  filter_upwards [hp _ hw ε he, v.wide (max M 1)] with i hi hv l hy a b
  have pay := hi (fun p : Entries l => p.2.val) (fun p => z p.1) (fun _ => hz _) (fun p => hy _ _ p.2.2)

  have wi := v.width_pos i
  obtain ⟨e,eq⟩ := hd i (d.stamp r R i) (d.lab r R P A t i)
  exact Pays.manifests
    (l := l) (z := fun _ x => d.pin r (D i) i (x.pair ⟨_,n.2⟩) n)
    (fee := fee ∘ z)
    pay (fun j => mul_nonneg wi.le (hf j)) (by positivity)
    ((d.consignment D r A q P t s).cut i)
    ((d.consignment D r A q P (n :: t) s).cut i) e
    (fun _ _ => eq _ _)
    (fun j => mul_le_mul_of_nonneg_left ((hm (Set.mem_range_self j)).trans (le_max_left ..)) wi.le)
    (mul_pos wi hw).le hv a b

end Drum
end OAI.NumberTheory.Langlands.LatticeModifications
