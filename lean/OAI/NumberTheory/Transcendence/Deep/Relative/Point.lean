module

public import OAI.NumberTheory.Transcendence.Deep.Gauss.PX
public import OAI.NumberTheory.Transcendence.Deep.RootSeq
public import OAI.NumberTheory.Transcendence.Deep.Lisse.TraceKit

/-!
# Valued points for measurement

Over the line, we use points valued in algebraically closed characteristic zero fields,
and the valuation subrings of such fields, with roots of the variable.
This file collects basic definitions for that setting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Curves Deep

namespace MeasureET.TracePt

abbrev gauss (L : Line ℚ) (p : ℕ) [Fact p.Prime] : TracePt L where
  Ω := PX.C p
  x := PX.Xc p
  ok := (PX.good L (PX.transcendental_Xc p)).ne_zero

abbrev generic (L : Line ℚ) : TracePt L where
  Ω := PX.D
  x := PX.Xd
  ok := (PX.good L PX.transcendental_Xd).ne_zero

variable (L : Line ℚ) {p : ℕ} [Fact p.Prime]

abbrev probe (σ : PX.Probe p) : (generic L).Hom (gauss L p) :=
  ⟨σ.toRingHom, PX.probe_X p σ⟩

abbrev gaussEnd (σ : PX.C p →ₐ[PX.K p] PX.C p) : (gauss L p).Hom (gauss L p) :=
  ⟨σ.toRingHom, σ.commutes (PX.Xk p)⟩

end MeasureET.TracePt

namespace Deep

variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S]

/-- Compatible p-power roots of the specified element. -/
structure RootsOf (p : ℕ) (x : R) where
  seq : RootSeq p R
  init : seq.z 0 = x

namespace RootsOf

variable {x : R} {y : S} (xs : RootsOf p x)

def z (n : ℕ) : R := xs.seq.z n

@[simp] lemma z_zero : xs.z 0 = x := xs.init

lemma z_next (n : ℕ) : xs.z (n+1) ^ p = xs.z n := xs.seq.compat n

lemma z_pow (n : ℕ) : xs.z n ^ (p^n) = x := (xs.seq.z_pow n).trans xs.init

lemma eq_of_le {xs xs' : RootsOf p x} {i j : ℕ} (h : i ≤ j)
    (he : xs.z j = xs'.z j) : xs.z i = xs'.z i :=
  RootSeq.eq_of_le h he

@[ext]
lemma ext {xs xs' : RootsOf p x} (h : ∀ n, xs.z n = xs'.z n) : xs = xs' := by
  obtain ⟨_, _⟩ := xs; obtain ⟨_, _⟩ := xs'
  exact RootsOf.mk.injEq .. |>.mpr (RootSeq.ext h)

def map (f : R →+* S) (h : f x = y) : RootsOf p y :=
  ⟨xs.seq.map f, by rw [RootSeq.map_z, xs.init, h]⟩

@[simp]
lemma map_z (f : R →+* S) (h : f x = y) (n) : (xs.map f h).z n = f (xs.z n) := rfl

variable {K L : Type*} [Field K] [Field L] {a : K} {b : L} (u : RootsOf p a)

def inv : RootsOf p a⁻¹ :=
  ⟨u.seq⁻¹, by rw [RootSeq.inv_z, u.init]⟩

@[simp] lemma inv_z (n) : u.inv.z n = (u.z n)⁻¹ := rfl

lemma map_inv (f : K →+* L) (h : f a = b) :
    u.inv.map f (show f a⁻¹ = b⁻¹ by rw [map_inv₀, h]) = (u.map f h).inv :=
  ext fun _ => map_inv₀ ..

lemma injective_map (f : K →+* L) (h : f a = b) :
    Function.Injective (fun u : RootsOf p a => u.map f h) :=
  fun _ _ e => ext fun n => f.injective (congrArg (fun bs => bs.z n) e)

variable [NeZero p]

def restrict (V : ValuationSubring K) (h : a ∈ V) : RootSeq p V :=
  u.seq.restrict V (by rw [u.init]; exact h)

@[simp] lemma restrict_z (V : ValuationSubring K) (h) (n) :
    ((u.restrict V h).z n : K) = u.z n := rfl

variable [IsAlgClosed K]

instance : Nonempty (RootsOf p a) :=
  (RootSeq.exists_field p a).elim fun _ h => ⟨⟨_, h⟩⟩

lemma bijective_map (f : K →+* L) (h : f a = b) :
    Function.Bijective (fun u : RootsOf p a => u.map f h) := by
  refine ⟨injective_map f h, fun bs => ?_⟩
  obtain ⟨u, ha, hmap⟩ := bs.seq.descends f (bs.init.trans h.symm)
  exact ⟨⟨u, ha⟩, ext fun n => congrArg (fun s => s.z n) hmap⟩

end RootsOf

abbrev PX.XRoot (p : ℕ) [Fact p.Prime] := RootsOf p (PX.Xc p)

end Deep

namespace MeasureET.TraceKit

variable {L : Line ℚ} {a : ℚ} (K : TraceKit L a) {p : ℕ} [NeZero p]
  {y z : TracePt L}

def roots (g : K.Arrow y) (xs : RootsOf p K.base.x) : RootsOf p y.x where
  seq := {
    z := fun n => K.root g (p^n) ⟨xs.z n, xs.z_pow n⟩
    compat := fun n => Eq.symm <| K.root_pow g _ _ _ (pow_succ ..) _ _ (xs.z_next n).symm
  }
  init := by simpa using (K.root g (p^0) ⟨xs.z 0, xs.z_pow 0⟩).property

lemma roots_z (g : K.Arrow y) (xs : RootsOf p K.base.x) (n : ℕ) :
    (K.roots g xs).z n = K.root g (p^n) ⟨xs.z n, xs.z_pow n⟩ := rfl

lemma roots_pre (g : K.Arrow y) (k : K.Γ) (xs : RootsOf p K.base.x) (n : ℕ) :
    (K.roots (K.pre g k) xs).z n =
      K.root g (p^n) (K.rootAct _ k ⟨xs.z n, xs.z_pow n⟩) :=
  congrArg Subtype.val (K.root_pre ..)

lemma roots_change (i : y.Hom z) (g : K.Arrow y) (xs : RootsOf p K.base.x) :
    K.roots (K.changePt i g) xs = (K.roots g xs).map i.f i.map_x :=
  RootsOf.ext fun _ => K.root_change ..

lemma roots_start (xs : RootsOf p K.base.x) : K.roots K.start xs = xs :=
  RootsOf.ext fun _ => congrArg Subtype.val (K.root_start ..)

end MeasureET.TraceKit
end OAI.NumberTheory.Transcendence
