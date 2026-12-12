module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Pairing
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Pairing on a basis is primitive

If the pairing of P and Q is trivial, construct an effective
divisor linearly equivalent to n[O], invariant by P and Q.
Then there cannot be more than n distinct points generated.
We make do without the principal-divisor degree theorem.
-/

@[expose] public section
noncomputable section
open Finset Module

namespace OAI.NumberTheory.Transcendence.Modularity.EC.Pairing

variable {k : Type} [Field k] {E : EC k}

lemma chord_finset (s : Finset E.Pt) :
    ∃ g : E.FK, divisor g =
      (∑ P ∈ s, atom P) - s.card • atom 0 - atom (∑ P ∈ s, P) + atom 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert P s hn ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨f,-,hf⟩ := exists_chord P (∑ Q ∈ s, Q)
    refine ⟨g+f, ?_⟩
    rw [map_add,hg,hf,sum_insert hn,sum_insert hn, card_insert_of_notMem hn, succ_nsmul]
    abel

lemma atom_nonneg (P : E.Pt) : 0 ≤ atom P := by
  intro Q
  simp only [atom,Pi.zero_apply]
  split <;> simp


variable [IsAlgClosed k]

def shifted (n : ℕ) (g : E.FK) := divisor g + n • atom 0

lemma positive {n : ℕ} (hn : n ≠ 0) (g : E.FK) : ∃ R, 0 < shifted n g R := by
  by_contra! h
  have he : shifted n g ≤ 0 := h
  rw [shifted] at he
  have hd := divisor_nonneg (g := -g) (by
    rw [map_neg,neg_nonneg]
    exact le_trans (le_add_of_nonneg_right (nsmul_nonneg (atom_nonneg 0) _)) he)
  rw [map_neg, neg_eq_zero] at hd
  have h0 := he 0
  simp [hd] at h0
  omega

lemma impossible {n : ℕ} {g : E.FK} (h : 0 ≤ shifted n g)
    (s : Finset E.Pt) (hs : s.card = n+1) (hp : ∀ R ∈ s, 0 < shifted n g R) : False := by
  classical
  have he : ∑ R ∈ s, atom R ≤ shifted n g := by
    intro R
    rw [Finset.sum_apply]
    simp only [atom,sum_ite_eq]
    split
    next hr => exact hp R hr
    next => exact h R
  obtain ⟨f,hf⟩ := chord_finset s
  have hh : atom (∑ R ∈ s, R) ≤ divisor (g-f) := by
    rw [map_sub,hf,hs,succ_nsmul]
    apply sub_nonneg.mp
    convert sub_nonneg.mpr he using 1
    unfold shifted
    abel
  rw [divisor_nonneg ((atom_nonneg _).trans hh)] at hh
  exact (show ¬(1 : ℤ) ≤ 0 by decide) (by simpa using hh (∑ R ∈ s, R))



variable {n : ℕ}

def orbit (E : EC k) (n : ℕ) : Submodule k E.K :=
  Submodule.span k (Set.range (fun P : E.torsion n => (fn P).val))

omit [IsAlgClosed k] in
lemma mem_orbit (P : E.torsion n) : (fn P).val ∈ orbit E n :=
  Submodule.subset_span ⟨P,rfl⟩

omit [IsAlgClosed k] in
lemma div_of_smul {f g : E.FK} {a : k} (h : g.val = a • f.val) : divisor g = divisor f := by
  have ha : a ≠ 0 := by rintro rfl; exact g.ne (h.trans (zero_smul ..))
  have e : g = E.constant (.ofMul (Units.mk0 a ha)) + f := FK.ext (h.trans (Algebra.smul_def ..))
  simp [e]

omit [IsAlgClosed k] in
lemma effective (x : E.K) (h : x ∈ orbit E n) : ∀ g : E.FK, g.val = x → 0 ≤ shifted n g := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P,rfl⟩ := hx
    intro g e
    rw [FK.ext e,shifted,fn_div,D_eq,← smul_add,sub_add_cancel]
    exact nsmul_nonneg (atom_nonneg _) _
  | zero =>
    exact fun g e => (g.ne e).elim
  | add x y _ _ hx hy =>
    intro g e
    obtain rfl|xne := eq_or_ne x 0
    · exact hy g (by simpa using e)
    obtain rfl|yne := eq_or_ne y 0
    · exact hx g (by simpa using e)
    specialize hx (.mk x xne) rfl
    specialize hy (.mk y yne) rfl
    intro R
    simp only [shifted,Pi.add_apply]
    exact (le_min (hx R) (hy R)).trans (by
      simp only [shifted,Pi.add_apply, min_add_add_right]
      exact add_le_add (R.divisor_add e) le_rfl)

  | smul a x _ hx =>
    intro g e
    have xne : x ≠ 0 := by rintro rfl; exact g.ne (e.trans (smul_zero _))
    rw [shifted,div_of_smul (f := .mk x xne) e]
    exact hx _ rfl


def op (P : E.torsion n) : E.K →ₗ[k] E.K :=
  (fn P).val • (tauK P.val).toLinearMap

def act (P : E.torsion n) (g : E.FK) : E.FK := fn P + τ P.val g

lemma val_act (P : E.torsion n) (g : E.FK) : (act P g).val = op P g.val := rfl

lemma translate (P : E.torsion n) (g : E.FK) :
    shifted n (act P g) = shift P.val (shifted n g) := by
  rw [shifted,act,map_add,shift_div,fn_div,D,smul_sub,shifted,map_add,map_nsmul]
  abel

lemma stable (P : E.torsion n) : ∀ ⦃x⦄, x ∈ orbit E n → op P x ∈ orbit E n := by
  change orbit E n ≤ Submodule.comap (op P) (orbit E n)
  apply Submodule.span_le.mpr
  rintro _ ⟨Q,rfl⟩
  change op P (fn Q).val ∈ orbit E n
  obtain ⟨a,ha⟩ := constant_of_divisor (g := act P (fn Q) - fn (P+Q)) (by
    rw [act,map_sub,fn_add,sub_self])
  rw [← val_act, sub_eq_iff_eq_add.mp ha, FK.val_add]
  change algebraMap k E.K a.toMul.val * _ ∈ _
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (mem_orbit _)


lemma commute {P Q : E.torsion n} (h : pair P Q = 0) (x : E.K) :
    op P (op Q x) = op Q (op P x) := by
  have hc := pair_spec P Q
  rw [h,map_zero,comm,diff_eq,diff_eq,eq_comm,sub_eq_zero,sub_eq_sub_iff_add_eq_add] at hc
  obtain rfl|hne := eq_or_ne x 0
  · simp
  let g : E.FK := .mk _ hne
  suffices act P (act Q g) = act Q (act P g) from congrArg FK.val this
  unfold act
  rw [map_add,map_add,← τ_add,← τ_add,add_comm P.val,← add_assoc,
    add_comm (fn P),hc]
  abel


private lemma joint {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Nontrivial V] (f g : Module.End k V) (h : ∀ x, f (g x) = g (f x)) :
    ∃ (a b : k) (x : V), x ≠ 0 ∧ f x = a • x ∧ g x = b • x := by
  obtain ⟨a,ha⟩ := f.exists_eigenvalue
  have := Submodule.nontrivial_iff_ne_bot.mpr ha
  let g' : Module.End k (f.eigenspace a) := g.restrict (by
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [h,hx,map_smul])
  obtain ⟨b,hb⟩ := g'.exists_eigenvalue
  obtain ⟨x,hx⟩ := hb.exists_hasEigenvector
  exact ⟨a,b,x,fun e => hx.2 (Subtype.ext e), Module.End.mem_eigenspace_iff.mp x.property,
    congrArg Subtype.val hx.apply_eq_smul⟩


lemma invariant_of_eigen (P : E.torsion n) (g : E.FK) {a : k}
    (h : op P g.val = a • g.val) :
    shift P.val (shifted n g) = shifted n g := by
  rw [← translate,shifted,shifted,div_of_smul ((val_act P g).trans h)]


lemma invariant [NeZero n] (P Q : E.torsion n) (h : pair P Q = 0) :
    ∃ g : E.FK, 0 ≤ shifted n g ∧ shift P.val (shifted n g) = shifted n g ∧
      shift Q.val (shifted n g) = shifted n g := by
  have : Nontrivial (orbit E n) :=
    ⟨⟨⟨_,mem_orbit P⟩,0,fun e => (fn P).ne (congrArg Subtype.val e)⟩⟩
  have : FiniteDimensional k (orbit E n) := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  let f (R : E.torsion n) : Module.End k (orbit E n) :=
    (op R).restrict (fun _ hx => stable R hx)
  obtain ⟨a,b,x,hx,ha,hb⟩ := joint (f P) (f Q) (fun x => Subtype.ext (commute h x.val))
  let g : E.FK := .mk x.val (fun e => hx (Subtype.ext e))
  exact ⟨g,effective _ x.property g rfl,
    invariant_of_eigen P g (a := a) (congrArg Subtype.val ha),
    invariant_of_eigen Q g (a := b) (congrArg Subtype.val hb)⟩


lemma pair_primitive [NeZero n] (P Q : E.torsion n)
    (hind : ∀ a b : ZMod n, a • P = b • Q → a = 0 ∧ b = 0) :
    IsPrimitiveRoot (pair P Q).toMul n := by
  classical
  refine ⟨pair_pow P Q, fun m hm => ?_⟩
  let A := m • P
  obtain ⟨g,hg,hp,hq⟩ := invariant A Q ((pair_nsmul m P Q).trans hm)
  obtain ⟨R,hR⟩ := positive (NeZero.ne n) g

  rw [← ZMod.natCast_eq_zero_iff]
  by_contra h
  let u (b : ZMod n) := R + (b • Q).val
  have hui : Function.Injective u := by
    intro a b e
    have he : a • Q = b • Q := Subtype.ext (add_left_cancel e)
    exact sub_eq_zero.mp (hind 0 (a-b) (by rw [sub_smul,he,sub_self,zero_smul])).2
  have ne : R + A.val ∉ univ.image u := by
    intro he
    obtain ⟨b,-,hb⟩ := mem_image.mp he
    exact h (hind m b ((Nat.cast_smul_eq_nsmul ..).trans
      (Subtype.ext (add_left_cancel hb.symm)))).1
  apply impossible hg (insert (R+A.val) (univ.image u))
  · rw [card_insert_of_notMem ne, card_image_of_injective _ hui, card_univ, ZMod.card]

  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact hR.trans_eq (congrFun hp.symm _)
    obtain ⟨b,-,rfl⟩ := mem_image.mp hx
    have e (i : ℕ) : 0 < shifted n g (R + i • Q.val) := by
      induction i with
      | zero => simpa using hR
      | succ i ih =>
        rw [succ_nsmul,← add_assoc]
        exact ih.trans_eq (congrFun hq.symm _)
    unfold u
    rw [← ZMod.natCast_zmod_val b, Nat.cast_smul_eq_nsmul]
    exact e _

end OAI.NumberTheory.Transcendence.Modularity.EC.Pairing
