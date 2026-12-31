module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Padded
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Turret.Flue

/-!
# Peak Layers: padded extraction compatible with year marks

P4 `peak:tester`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter Topology

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}

variable (v)

/-- Layer condition sufficient to certify a wide-station Mark, and implied by a
small-station Mark (both for eventual layers). Keeping role sparsity here is essential for
stitching tests. -/
structure Syllable (x : Qty) (t : v.turret.T)
    (A : v.Years → Tokens) (m : v.Years → Marker) : Prop where
  role : RoleSpare v.wheel.U (A ∘ Prod.mk t)
  age : ∀ᶠ i in v.wheel.U.f,
    let X := A (t,i); let z := m (t,i); let K := v.wheel.K i
    (X ⊆ K.tokens ∧ X.Fits v.F) ∧
      (K.Marked X z ∧ z.slots = v.F.slots) ∧ v.wheel.Gate z ∧
      v.F.supports X.width ∧ x ≤ X.width ∧ ∀ c, X.width c ≤ x c + 1

variable {v}
variable {x : Qty} {A : v.Years → Tokens} {m : v.Years → Marker}

theorem syllables (h : Mark v.st x A m) :
    ∀ᶠ t in v.U.f, v.Syllable x t A m := by
  have u : ∀ᶠ y in v.st.U.f, ∀ c ∈ v.F, (A y).width c ≤ x c + v.st.pad + 1 :=
    (eventually_all_finset _).mpr fun c _ => h.width.upper c 1 zero_lt_one
  have p := (((((h.allowed.valid.and h.allowed.fits).and h.marked).and h.gate).and
    h.width.current).and h.width.le).and u
  refine (((UFrame.eventually_prod v.U).mp p).and h.trim).mono fun t ⟨ht,r⟩ => ⟨r,ht.mono ?_⟩
  rintro i ⟨⟨⟨⟨⟨word,mark⟩,gate⟩,sup⟩,le⟩,up⟩
  refine ⟨word, mark, gate, sup, le, fun c => ?_⟩
  by_cases e : c ∈ v.F
  · simpa [show v.st.pad = 0 from rfl] using up c e
  · rw [sup c e,h.width.supports c e,zero_add]
    exact zero_le_one

/-- From an outer predicate and its consequence year-wise. -/
lemma year {V : v.turret.T → Prop} {Q : v.Years → Prop} (h : ∀ᶠ t in v.U.f, V t)
    (g : ∀ t, V t → ∀ᶠ i in v.wheel.U.f, Q (t,i)) :
    ∀ᶠ y in v.st.U.f, Q y :=
  (UFrame.eventually_prod v.U).mpr (h.mono g)

theorem mark_syllables (w : v.F.White x) (h : ∀ᶠ t in v.U.f, v.Syllable x t A m) :
    Mark v.wide x A m where
  white := w
  trim := h.mono fun _ a => a.role
  allowed := ⟨year h fun _ a => a.age.mono fun _ e => e.1.1,
    year h fun _ a => a.age.mono fun _ e => e.1.2⟩
  marked := year h fun _ a => a.age.mono fun _ e => e.2.1
  gate := year h fun _ a => a.age.mono fun _ e => e.2.2.1
  width := {
    supports := w.1
    current := year h fun _ a => a.age.mono fun _ e => e.2.2.2.1
    le := year h fun _ a => a.age.mono fun _ e => e.2.2.2.2.1
    upper := fun c _ p => year h fun _ a =>
      a.age.mono fun _ e => (e.2.2.2.2.2 c).trans (le_add_of_nonneg_right p.le)
  }

instance countableWhite : Countable { x : Qty // v.F.White x } := by
  refine Function.Injective.countable (f := fun x => v.F.pack x.1) fun x y e => ?_
  exact Subtype.ext (x.2.1.extend_pack.symm.trans ((congrArg v.F.extend e).trans y.2.1.extend_pack))

end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
