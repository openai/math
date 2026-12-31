module

public import OAI.NumberTheory.Langlands.LatticeModifications.BenchDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.SpinFresh.Bright
import OAI.NumberTheory.Langlands.LatticeModifications.SpinFresh.Pinch
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Homogeneous matrices in a viewer

The syntax of `SpinFresh.Test`, restricted to free vertices (values of
wires), extended to allow evaluation on competitors using storage support
disjoint from coefficient supports. In this way one can test freshness
against *all* multipliers in the window on independent factors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ViewFresh

open scoped Ac

variable {B : Bench} {H : Heart} {e : B.Eye H} {X Y Z R : B.N} {r b : B.S.Region}

structure Tone (e : B.Eye H) where
  obj : B.N
  dil : ∀ n : ℕ, 0 < n → IsoA (e.eval obj) (e.eval obj)

abbrev Arr (e : B.Eye H) (X Z : B.N) := Mor (e.eval X) (e.eval Z)

def Even (X Z : Tone e) (f : Arr e X.obj Z.obj) : Prop :=
  ∀ n h, f ≫ₐ (Z.dil n h).hom = (X.dil n h).hom ≫ₐ f

def Step (X Z : Tone e) (f : Arr e (X.obj ⊗ₒ Y) Z.obj) : Prop :=
  ∀ n h, f ≫ₐ (Z.dil n h).hom = n • (e.active.wr (X.dil n h).hom Y ≫ₐ f)

abbrev Family (e : B.Eye H) (Y X Z : B.N) :=
  ∀ R : B.N, Arr e R (Y ⊗ₒ R) → Arr e (X ⊗ₒ R) (Z ⊗ₒ R)

/-- Linear term, inserting the viewer multiplier. -/
def linear (f : Arr e (X ⊗ₒ Y) Z) : Family e Y X Z :=
  fun R w => e.active.wl X w ≫ₐ e.eval.map (tAssoc X Y R).inv ≫ₐ e.active.wr f R

/-- Homogeneous matrix with coefficient supports contained in r. -/
inductive Test (e : B.Eye H) (Y : B.N) (r : B.S.Region) :
    (X Z : Tone e) → Family e Y X.obj Z.obj → Prop
| const {X Z : Tone e} {f} (h : Even X Z f) (hf : e.store.Supports r f) :
    Test e Y r X Z (fun R _ => e.active.wr f R)
| lin {X Z : Tone e} {f} (h : Step (Y := Y) X Z f) (hf : e.store.Supports r f) :
    Test e Y r X Z (linear f)
| add {X Z : Tone e} {F G} (hf : Test e Y r X Z F) (hg : Test e Y r X Z G) :
    Test e Y r X Z (fun R w => F R w + G R w)
| seq {X Z V : Tone e} {F G} (hf : Test e Y r X Z F) (hg : Test e Y r Z V G) :
    Test e Y r X V (fun R w => F R w ≫ₐ G R w)

/-- Viewer-level simultaneous maximality: for any homogeneous matrix,
all competitors with supports disjoint from coefficients. -/
structure Spins (e : B.Eye H) (v : Spigot Y) : Prop where
  rank : B.rank v.carrier = 1
  top {r X Z F} : Test e Y r X Z F →
    ∀ R (w : Arr e R (Y ⊗ₒ R)), B.rank R = 1 →
      ∀ s, e.store.Supports s w → Disjoint r s →
        (len H.C).rk (F R w) ≤ (len H.C).rk (F v.carrier (e.eval.map v.val))

/-- Degree d. -/
def pitch (e : B.Eye H) (X : B.N) (d : ℕ) : Tone e where
  obj := X
  dil n h := (QLinear.isIso_nsmul_aid _ (n^d) (Nat.pow_pos h)).iso

theorem pitch_even (d : ℕ) (f : Arr e X Z) :
    Even (pitch e X d) (pitch e Z d) f := by
  intro n _
  change f ≫ₐ (n^d • aid _) = (n^d • aid _) ≫ₐ f
  rw [SpinFresh.seq_ns, SpinFresh.ns_seq, Mor.seq_aid, Mor.aid_seq]

theorem pitch_step (d : ℕ) (f : Arr e (X ⊗ₒ Y) Z) :
    Step (pitch e X d) (pitch e Z (d+1)) f := by
  intro n _
  have wn (k : ℕ) :
      e.active.wr (k • aid (e.eval X)) Y = k • aid _ := by
    induction k with
    | zero => rw [zero_smul, zero_smul, e.active.wr_zero]
    | succ k ih => rw [succ_nsmul, succ_nsmul, e.active.wr_add, ih, e.active.wr_aid]
  change f ≫ₐ (n^(d+1) • aid _) = n • (e.active.wr (n^d • aid _) Y ≫ₐ f)
  rw [wn, SpinFresh.seq_ns, SpinFresh.ns_seq, Mor.seq_aid, Mor.aid_seq, pow_succ, mul_nsmul]

/-- Direct sum. -/
def bundle (X Z : Tone e) : Tone e where
  obj := bip X.obj Z.obj
  dil n h := (e.eval.bipIso _ _).trans <|
    (bip.iso (X.dil n h) (Z.dil n h)).trans (e.eval.bipIso _ _).symm

open bip

theorem bundle_fst (X Z : Tone e) :
    Even (bundle X Z) X (e.eval.map fst) := by
  intro n h
  dsimp only [bundle, IsoA.trans_hom, IsoA.symm_hom, iso]
  rw [Mor.seq_assoc, Mor.seq_assoc, e.eval.bipIso_inv_fst, map_fst, e.eval.bipIso_hom_fst_seq]

theorem bundle_inl (X Z : Tone e) :
    Even X (bundle X Z) (e.eval.map inl) := by
  intro n h
  dsimp only [bundle, IsoA.trans_hom, IsoA.symm_hom, iso]
  rw [e.eval.bipIso_inl_hom_seq, inl_map_seq, e.eval.bipIso_inl_inv]

theorem bundle_snd (X Z : Tone e) :
    Even (bundle X Z) Z (e.eval.map snd) := by
  intro n h
  dsimp only [bundle, IsoA.trans_hom, IsoA.symm_hom, iso]
  rw [Mor.seq_assoc, Mor.seq_assoc, e.eval.bipIso_inv_snd, map_snd, e.eval.bipIso_hom_snd_seq]

theorem bundle_inr (X Z : Tone e) :
    Even Z (bundle X Z) (e.eval.map inr) := by
  intro n h
  dsimp only [bundle, IsoA.trans_hom, IsoA.symm_hom, iso]
  rw [e.eval.bipIso_inr_hom_seq, inr_map_seq, e.eval.bipIso_inr_inv]

end OAI.NumberTheory.Langlands.LatticeModifications.ViewFresh
