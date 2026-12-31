module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mid.Inject
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Canopy
public import OAI.NumberTheory.Langlands.GenericCylinder
import OAI.CategoryTheory.Langlands.ReductionTensor
import OAI.CategoryTheory.Langlands.TailTensorExact
import OAI.CategoryTheory.Langlands.TailTensorLength

/-!
# Matrix amplification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mid

open CategoryTheory.Langlands

open Filter _root_.Topology
open scoped Ac

variable [GenericKit.{0}] {I : Type} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {X : I → Type}

variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))]
  {Z : Zone X}

namespace Glass
variable {M : Ac.{0}} [Abel M] [TauDepth M] [Measured M] [LengthComplete M]
  [LocalCore M] [SemTensor M] [TailTensor M] [Subsingleton (Eval M)]
  {X : FB M}

def amplify (A : FB M) : Glass X (X ⊗ₒ A) where
  cut := Stack.amp A
  red d x := x.tensor (⊤ : Sb (win d A))
  cost := len _ (gen M A)
  cut_rk x := by
    change rk (x.tensor (⊤ : Sb (gen M A))) = _
    rw [Sb.rk_tensor, Sb.rk_top, mul_comm]
  red_rk d x := by
    change rk (x.tensor (⊤ : Sb (win d A))) = _
    rw [Sb.tensor_top, len_gen]
    change (len M).rk (x.incl ▷ₐ win d A) = _
    rw [(len M).rk_monic (monic_tensor_win _ (killed_win ..) x.incl_monic)]
    obtain ⟨e⟩ := (evalLaw M).nonempty_of_neZero
    have h := evlen_tensor_win e ((killed_win ..).sub x) A
    simp only [evlen_scalar] at h
    exact h.trans (mul_comm ..)
  bot d := Sb.bot_tensor ..
  sup d x y := Sb.sup_tensor ..
  clear d x := by
    unfold Stack.amp
    rw [genRed_tensor, genRed_top]

end Glass

structure Extra (C : I → Ac.{0}) [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)] (U : UFrame I) where
  A (i : I) : FB (C i)
  k : I → ℝ
  pos (i) : 0 < k i
  len : ∀ᶠ i in U.f, len _ (gen _ (A i)) = k i

variable (a : Auction C U Z) (d : Extra C U)

def expand : Auction C U Z where
  c := {
    bundle := fun i => a.c.bundle i ⊗ₒ d.A i
    cut := fun i x => Stack.amp (d.A i) (a.c.cut i x)
    unit := fun i => a.c.unit i * d.k i
    mass := fun i => a.c.mass i * d.k i
    unit_pos := fun i => mul_pos (a.c.unit_pos i) (d.pos i)
    mass_pos := fun i => mul_pos (a.c.mass_pos i) (d.pos i)
  }
  valid := by
    constructor
    · refine a.valid.mass_le.imp fun k h => h.mono fun i hi => ?_
      simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right hi (d.pos i).le)
    · refine a.valid.cut_le.imp fun k h => ?_
      filter_upwards [h, d.len] with i hi e x
      change rk ((a.c.cut i x).tensor (⊤ : Sb (gen _ (d.A i)))) ≤ _
      rw [Sb.rk_tensor, Sb.rk_top, e]
      simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right (hi x) (d.pos i).le)
  s := a.s
  pos := a.pos

lemma expand_basis (i : I) : (expand a d).basis i = a.basis i * d.k i :=
  (mul_assoc ..).symm

def widen : Loupe a (expand a d) where
  g i := Glass.amplify (d.A i)
  ratio := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [d.len] with i e
    change 1 = (len _ (gen _ (d.A i))) * _ / _
    rw [e, expand_basis, mul_comm (d.k i), div_self]
    exact (mul_pos (a.basis_pos i) (d.pos i)).ne'
  fair x := by
    simp only [Capsule.Affordable, expand]
    simp_rw [← mul_assoc, mul_le_mul_iff_left₀ (d.pos _)]
  near _ _ pos := Eventually.of_forall fun i x _ => by
    change rdist ((expand a d).c.cut i x) _ ≤ _
    rw [rdist_self]
    exact (mul_pos pos ((expand a d).c.mass_pos i)).le

section Rotor
variable {M : Ac.{0}} [Abel M] [TauDepth M] [Measured M] [LengthComplete M]
  [LocalCore M] [SemTensor M] [TailTensor M]
  (X A : FB M)

def flip : IsoA ((X ⊗ₒ A) ⊗ₒ A) ((X ⊗ₒ A) ⊗ₒ A) :=
  (tAssoc X A A).trans (((tLeft X).iso (tBraid A A)).trans (tAssoc X A A).symm)

def rotor : Glass ((X ⊗ₒ A) ⊗ₒ A) ((X ⊗ₒ A) ⊗ₒ A) :=
  Glass.along (f := (flip X A).hom)
    (fun d => ((win d).iso (flip X A)).hom_monic)

lemma spin (x : Sb ((gen M X ⊗ₒ gen M A) ⊗ₒ gen M A)) :
    let e := tAssoc (gen M X) (gen M A) (gen M A)
    e.sub ((rotor X A).cut x) =
      ((tLeft (gen M X)).iso (tBraid (gen M A) _)).sub (e.sub x) := by
  intro e
  change e.hom.push (((gen M).map ((tAssoc X A A).hom ≫ₐ
    ((aid X ⊗ₐ (tBraid A A).hom) ≫ₐ (tAssoc X A A).inv))).push x) = _
  rw [AF.map_seq, AF.map_seq, gen_tensor, AF.map_aid, Mor.seq_push, Mor.seq_push]
  change e.hom.push (e.inv.push _) = _
  rw [← Mor.seq_push, IsoA.inv_hom, Mor.aid_push]
  rfl

lemma fixed (x : Sb (gen M X)) :
    (rotor X A).cut (Stack.amp (X := X ⊗ₒ A) A (Stack.amp A x)) =
      Stack.amp (X := X ⊗ₒ A) A (Stack.amp A x) := by
  let e := tAssoc (gen M X) (gen M A) (gen M A)
  apply e.sub.injective
  refine (spin X A _).trans ?_
  let y := (x.tensor (⊤ : Sb (gen M A))).tensor (⊤ : Sb (gen M A))
  let b := tBraid (gen M A) (gen M A)
  change (aid _ ⊗ₐ b.hom).push (e.hom.push y) = e.hom.push y
  unfold y e
  rw [Sb.assoc_push_tensor, Sb.top_tensor_top, Sb.push_tensor,
    Mor.aid_push, Mor.push_top, b.hom_epic.range]

lemma cost (x : Sb (gen M (X ⊗ₒ A))) :
    let y := Stack.amp A x
    Stack.swapDist (U := gen M X) x ≤ rdist y ((rotor X A).cut y) := by
  intro y
  let e := tAssoc (gen M X) (gen M A) (gen M A)
  have h : Stack.swapDist (U := gen M X) x = rdist (e.sub y) (e.sub ((rotor X A).cut y)) :=
    congrArg (rdist (e.sub y)) (spin X A y).symm
  rw [h]
  exact e.hom.dist_push_le _ _

end Rotor

def shuffle : Loupe (expand (expand a d) d) (expand (expand a d) d) where
  g i := rotor (a.c.bundle i) (d.A i)
  ratio := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
    change 1 = 1 * _ / _
    rw [one_mul, div_self (Auction.basis_pos ..).ne']
  fair _ := Iff.rfl
  near _ _ hp := Eventually.of_forall fun i x _ => by
    refine le_trans (rdist_eq_zero.mpr ?_).le ?_
    · exact fixed _ _ (a.c.cut i x)
    exact (mul_pos hp ((expand (expand a d) d).c.mass_pos i)).le

lemma descend [Serre.Available.{0}] [U.CI] {w : ℝ}
    (c : (expand a d).Clears w) (one : ∀ i, d.k i = 1)
    (p : ∀ᶠ i in U.f, Stack.Drops (a.c.bundle i) (d.A i)) : a.Clears w := by
  apply (widen a d).back c
  intro j hj K k
  let l := widen (expand a d) d
  have t := (l.wins hj.1 _).mp k
  have h := t.close (((shuffle a d).wins hj.1 _).mp t) (l.clears c) hj
  have e (i) :
      ∃ z : Sb (gen _ (a.c.bundle i)), Stack.Drops (a.c.bundle i) (d.A i) →
        rdist (K i) ((widen a d).g i |>.cut z) ≤
          rdist (l.via K i) ((shuffle a d).via (l.via K) i) := by
    by_cases q : Stack.Drops (a.c.bundle i) (d.A i)
    · obtain ⟨z, hz⟩ := q (K i)
      exact ⟨z, fun _ => (rdist_comm ..).le.trans (hz.trans (cost _ _ (K i)))⟩
    · exact ⟨⊥, fun r => (q r).elim⟩
  choose J le using e
  refine ⟨J, squeeze_zero' ?_ ?_ h⟩
  · exact Eventually.of_forall fun _ => div_nonneg (rdist_nonneg ..) (Auction.basis_pos ..).le
  · filter_upwards [p] with i q
    rw [expand_basis (expand a d), one, mul_one]
    exact div_le_div_of_nonneg_right (le i q) (Auction.basis_pos ..).le

end OAI.NumberTheory.Langlands.LatticeModifications.Mid
