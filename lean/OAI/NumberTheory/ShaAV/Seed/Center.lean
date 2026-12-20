module

public import OAI.NumberTheory.ShaAV.Seed.Stages

set_option backward.isDefEq.respectTransparency false

/-!
# Centering the marks at an auxiliary origin

On untwisting by the auxiliary origin a, the center of the torsor gives a
locally rational point of X. For an ordinary request we use one mark:
the D-fold multiple of that point. For a switch request we use the point
itself and its translate by τ.
-/

@[expose] public section
noncomputable section

namespace SAV.Approx

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits

variable {X : AV} {F : Amb} {d : X.Defined F}

def anchor (T : Twist (X.auto d)) (a : X) {p : Nat.Primes} (e : Pad p) : X :=
  T.ctr e - a

variable {T : Twist (X.auto d)} {S : Finset Nat.Primes} {u : ParamV} {p : Nat.Primes}
variable {K : Amb} [NumberField K] {a : X}

lemma Origin.rat_anchor (h : Origin S u p T K a) (e : Pad p) :
    X.Rat (K ⊔ padQ e) (anchor T a e) :=
  (X.auto_defined_of_le d (h.le.trans le_sup_left)).mp
    (((T.defined_ctr e).mono le_sup_right).sub_twist (h.defined.mono le_sup_left))

lemma Origin.cov_anchor (h : Origin S u p T K a)
    {g : AutC} (hg : Fixes g K) {e e' : Pad p} (he : PadIso e e' g) :
    X.act g (anchor T a e) = anchor T a e' := by
  let i : fixer F := ⟨g, hg.mono h.le⟩
  change (X.auto d).act i (T.ctr e - a) = T.ctr e' - a
  rw [← T.sub_act, T.cov e e' i he, h.defined i hg]

lemma Origin.marks_one (h : Origin S u p T K a) :
    Marks u K (ell u - u.Y) (fun e : Pad p => fun _ : Unit => u.D • anchor T a e) where
  pos := by money
  size := .inl ⟨by simp, (Nat.sub_add_cancel (by money)).le⟩
  rat e _ := (d.mono (h.le.trans le_sup_left)).rat_nsmul _ (h.rat_anchor e)
  sep _ i j hij := (hij (Subsingleton.elim _ _)).elim
  cov g hg e e' he _ := by rw [(d (hg.mono h.le)).act_nsmul, h.cov_anchor hg he]

open Classical in
def pair {X : AV} (τ : X) : Finset X := {0, τ}

@[simp] lemma mem_pair {τ i : X} : i ∈ pair τ ↔ i = 0 ∨ i = τ := by simp [pair]

lemma pair_tors {τ : X} (ht : u.D • τ = 0) (i : pair τ) : u.D • i.val = 0 := by
  rcases mem_pair.mp i.property with h|h
  · rw [h, smul_zero]
  · rw [h, ht]

lemma pair_nonempty (τ : X) : Nonempty (pair τ) := ⟨0, by simp⟩

lemma Origin.marks_pair (h : Origin S u p T K a) {τ : X} (ht : u.D • τ = 0)
    (hsep : ∀ e : Pad p, ∀ x y : X, u.D • x = u.D • y → x ≠ y → X.chord (.fin e) x y = 1) :
    Marks u K (ordSw u) (fun e : Pad p => fun i : pair τ => anchor T a e + i.val) where
  pos := ordSw_pos u
  size := .inr ⟨by classical simpa [pair] using Finset.card_insert_le 0 ({τ} : Finset X),
    by money⟩
  rat e i := (d.mono (h.le.trans le_sup_left)).rat_add (h.rat_anchor e)
    ((h.grid _ (pair_tors ht i)).mono le_sup_left)
  sep e i j hij := by
    apply hsep
    · rw [smul_add, smul_add, pair_tors ht i, pair_tors ht j]
    · exact fun he => hij (Subtype.ext (add_left_cancel he))
  cov g hg e e' he i := by
    rw [(d (hg.mono h.le)).act_add, h.cov_anchor hg he, (h.grid _ (pair_tors ht i)).act hg]

end SAV.Approx
