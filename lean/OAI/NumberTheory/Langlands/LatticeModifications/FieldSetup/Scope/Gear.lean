module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Bass
public import OAI.NumberTheory.Langlands.LatticeModifications.MoveSeed
public import OAI.NumberTheory.Langlands.LatticeModifications.Escape.FrobeniusBasis

/-!
# Integral rational root coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open ArithmeticGeometry.Langlands

open Escape Bands Rig _root_.OAI.NumberTheory.Langlands.Witt
open Classical

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} (l : S.Scope p)

abbrev KR (p : Nat.Primes) := resField (K₀ p)
abbrev WK (p : Nat.Primes) := WittVector p (KR p)

theorem gears :
    ∃ g : Matrix S.Emb S.Emb (WK p),
      IsUnit g ∧
      (∀ e j, WittVector.map (AG.pfrob (KR p) p) (g e j) = g (l.perm e) j) ∧
      (∀ e j, ¬ l.perm.SameCycle e j → g e j = 0) := by
  obtain ⟨m,hf,hz,hu⟩ := FrobeniusBasis.exists_matrix (k := KR p) p.val l.perm
  refine ⟨_,hu,fun e j => ?_,fun e j h => ?_⟩
  · rw [Matrix.map_apply, Matrix.map_apply, WittVector.map_teichmuller]
    change WittVector.teichmuller _ ((m e j)^p.val) = _
    rw [hf]
  · rw [Matrix.map_apply,hz _ _ h,WittVector.teichmuller_zero]

def gearMatrix := l.gears.choose

lemma gearMatrix_unit : IsUnit l.gearMatrix := l.gears.choose_spec.1

lemma gearMatrix_frob (e j) :
    WittVector.map (AG.pfrob (KR p) p) (l.gearMatrix e j) = l.gearMatrix (l.perm e) j :=
  l.gears.choose_spec.2.1 e j

lemma gearMatrix_zero (e j) : ¬ l.perm.SameCycle e j → l.gearMatrix e j = 0 :=
  l.gears.choose_spec.2.2 e j

variable {A B : Type} [CommRing A] [CommRing B] {i : Bool}

abbrev Cog (S : FieldSetup F) (i) := (std S.n i).Root × S.Emb

def gear (f : WK p →+* A) (x : Cog S i → A) : (std S.n i).Strip S.Emb A :=
  fun r e => ∑ j, f (l.gearMatrix e j) * x (r,j)

lemma map_gear (f : WK p →+* A) (g : A →+* B) (x : Cog S i → A) :
    (l.gear f x).along g = l.gear (g.comp f) (g ∘ x) := by
  funext r e
  simp [gear, Strip.along, Strip.shift]

lemma gear_zero (f : WK p →+* A) : l.gear (i:=i) f 0 = 0 := by ext; simp [gear]

lemma gear_add (f : WK p →+* A) (x y : Cog S i → A) :
    l.gear f (x+y) = l.gear f x + l.gear f y := by
  ext; simp [gear,mul_add,Finset.sum_add_distrib]

lemma gear_congr (f : WK p →+* A) (I : Ideal A) {x y : Cog S i → A}
    (h : ∀ k, x k - y k ∈ I) (r e) :
    l.gear f x r e - l.gear f y r e ∈ I := by
  rw [gear,gear,← Finset.sum_sub_distrib]
  exact I.sum_mem fun _ _ => by rw [← mul_sub]; exact I.mul_mem_left _ (h _)

lemma gear_mem (f : WK p →+* A) (I : Ideal A) {x : Cog S i → A}
    (h : ∀ k, x k ∈ I) (r e) : l.gear f x r e ∈ I :=
  I.sum_mem fun _ _ => I.mul_mem_left _ (h _)

open Matrix

lemma gear_onto (f : WK p →+* A) (x : (std S.n i).Strip S.Emb A) :
    ∃ y, l.gear f y = x ∧ ∀ I : Ideal A, (∀ r e, x r e ∈ I) → ∀ k, y k ∈ I := by
  obtain ⟨M,hM⟩ := l.gearMatrix_unit.map f.mapMatrix
  refine ⟨fun k => ((M⁻¹).val *ᵥ x k.1) k.2, ?_, fun I h k => ?_⟩
  · funext r; change (f.mapMatrix _) *ᵥ _ = _; rw [← hM]; simp
  · exact I.sum_mem fun _ _ => I.mul_mem_left _ (h ..)

def ratGear (x : Cog S i → ℤ) := l.gear (RingHom.id (WK p)) (fun k => (x k : WK p))

lemma along_ratGear (f : WK p →+* A) (x : Cog S i → ℤ) :
    (l.ratGear x).along f = l.gear f (fun k => (x k : A)) := by
  rw [ratGear,map_gear,RingHom.comp_id]
  congr 1; funext; simp

lemma frob_ratGear (x : Cog S i → ℤ) (r e) :
    WittVector.map (AG.pfrob (KR p) p) (l.ratGear x r e) =
      l.ratGear x r (l.perm e) := by
  simp [ratGear,gear,gearMatrix_frob]

def cogJ (x : Cog S i → ℤ) : l.J :=
  J.mk (Gauge.map Laurent.of (l.ratGear x).u) (by
    rw [Strip.u_along,Strip.u_shift]
    congr 1
    funext r e
    change Laurent.frob (Laurent.of (l.ratGear x r (l.perm.symm e))) = _
    rw [Laurent.frob_of,frob_ratGear,Equiv.apply_symm_apply]
    rfl)

lemma gauge_cogJ (x : Cog S i → ℤ) :
    J.gauge (l.cogJ x) = Gauge.map Laurent.of (l.ratGear x).u := rfl

lemma cogJ_unit (x : Cog S i → ℤ) : l.cogJ x ∈ J.unit _ _ _ _ := by
  rw [J.mem_unit,gauge_cogJ,Gauge.bounded_zero_iff]
  exact ⟨_,rfl⟩

def noteK (p : Nat.Primes) : WK p →+* WI p := WittVector.map (CpUnram.resLift p)

def voiceJ (p : Nat.Primes) : CpUnram p →+* WR p :=
  Frame.of.comp (Laurent.map (CpUnram.resLift p))

lemma gauge_voiceJ (j : l.J) : l.field.gauge j =
    Gauge.map (voiceJ p) (J.gauge j) := rfl

lemma voiceJ_of : (voiceJ p).comp Laurent.of =
    (algebraMap (WI p) (WR p)).comp (noteK p) := by
  ext x
  rw [voiceJ,RingHom.comp_apply,RingHom.comp_apply,Laurent.map_of]
  rfl

lemma voice_cogJ (x : Cog S i → ℤ) :
    l.field.gauge (l.cogJ x) =
      Gauge.map (algebraMap (WI p) (WR p))
        (l.gear (noteK p) fun k => x k).u := by
  rw [gauge_voiceJ,gauge_cogJ,← Gauge.map_comp_apply,voiceJ_of,Gauge.map_comp_apply,
    Strip.u_along,along_ratGear]
