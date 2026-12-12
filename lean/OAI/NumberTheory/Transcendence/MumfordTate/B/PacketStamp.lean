module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.Packet
public import OAI.NumberTheory.Transcendence.Curves.RCost.Split

/-!
# Framing an arithmetic packet

"Stamped" covers are used both to realize the packet and to give
auxiliary local fields for the vertical estimates. These are
arithmetic regular realizations of galois quotients with a chosen
sheet at the anchor. We need to know *exactly* which quotient.

We also need markings satisfying extra conditions at the
archimedean and Gauss fibers (Postmark and Receipt below).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B
open Matrix
open MeasureET Curves L

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
variable {C : Core T F} {ρ : GQ →* GL T ZHat}
variable (R : TraceRep C ρ) (p : ℕ) [Fact p.Prime]

def joint (m j : ℕ) :=
  (R.rhoMod (p^m)).prod (R.rootAct (p^j))

def rate (T F : Type) [Fintype T] [Fintype F] : ℕ :=
  Fintype.card (F ⊕ T) * Fintype.card (F ⊕ T)

structure Stamp (m j : ℕ) (A : Cover C.line) where
  route {y} : R.Arrow y → y.Fiber A
  changePt {y z : TracePt C.line} (f : y.Hom z) (g : R.Arrow y) (a : A) :
    (route (R.changePt f g)).val a = f ((route g).val a)
  onto {y} : Function.Surjective (route (y := y))
  eq {y} (g : R.Arrow y) (s t) :
    route (R.pre g s) = route (R.pre g t) ↔ joint R p m j s = joint R p m j t
  regular : A.Regular
  size : A.deg ≤ p ^ (rate T F * m + 2*j)

open scoped LaurentSeries

structure Address where
  y : TracePt C.line
  ev : ℚ⸨X⸩ → y.Ω
  decays : ℚ⸨X⸩ → Prop
  read : R.Arrow y → F ⊕ T → ℤ_[p]

variable {R p} {m j : ℕ} {A : Cover C.line}

abbrev Address.Valid (D : Address R p) : Prop := R.HasPackets D.ev D.decays D.read

namespace Stamp

variable (S : Stamp R p m j A)

def orbit (s : R.Γ) : C.Sheet A := S.route (R.pre R.startC s)

lemma surjective_orbit : Function.Surjective S.orbit :=
  S.onto.comp (R.bijective_pre _).surjective

lemma orbit_eq {s t} : S.orbit s = S.orbit t ↔ joint R p m j s = joint R p m j t :=
  S.eq ..

lemma orbit_perm (s : R.Γ) :
    ∃ π : Equiv.Perm (C.Sheet A), ∀ t, π (S.orbit t) = S.orbit (s*t) := by
  let f x := S.orbit (s * Function.surjInv S.surjective_orbit x)
  have h t : f (S.orbit t) = S.orbit (s*t) := by
    dsimp only [f]
    rw [orbit_eq, map_mul, map_mul, mul_right_inj, ← orbit_eq]
    exact Function.surjInv_eq ..
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, h⟩
  · intro x y
    obtain ⟨_,rfl⟩ := S.surjective_orbit x
    obtain ⟨_,rfl⟩ := S.surjective_orbit y
    simp [h, orbit_eq]
  · intro x
    obtain ⟨t,rfl⟩ := S.surjective_orbit x
    exact ⟨S.orbit (s⁻¹ * t), by rw [h, mul_inv_cancel_left]⟩

structure Postmark (M : Mark C (p^m) A) (w : F ⊕ T → ZMod (p^m)) : Prop where
  label (s) : M.label (S.orbit s) = (R.rhoMod (p^m) s).val *ᵥ w
  mon {q s a} : C.Along A q (S.orbit s) a → a = S.orbit (R.arch (.mk q) * s)

structure Receipt (M : Mark C (p^m) A) (D : Address R p)
    (w : F ⊕ T → ZMod (p^m)) : Prop where
  decays (r i) : D.decays ((M.J r).coord A.basis i)
  read (r) (g : R.Arrow D.y) :
    ∑ i, D.ev ((M.J r).coord A.basis i) * (S.route g).val (A.basis i) =
      if (PadicInt.toZModPow m ∘ D.read g) ⬝ᵥ w = r then 1 else 0

end Stamp

def Address.Service (D : Address R p) (bad : Set ℕ) : Prop :=
  ∀ (m j : ℕ) (w : F ⊕ T → ZMod (p^m)),
    ∃ (A : Cover C.line) (M : Mark C (p^m) A) (S : Stamp R p m j A),
      S.Postmark M w ∧ S.Receipt M D w ∧
      ∀ q : Nat.Primes, q.val ∉ bad → MumfordTate.F.GoodModel C.toBase A q.val

def ServiceTheorem : Prop :=
  ∀ {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
    {C : Core T F} {ρ : GQ →* GL T ZHat}
    {R : TraceRep C ρ} {p : ℕ} [Fact p.Prime] (D : Address R p),
    D.Valid → ∃ bad : Set ℕ, bad.Finite ∧ D.Service bad

end OAI.NumberTheory.Transcendence.MumfordTate.B
