module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Press
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Float
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Bays.BayPrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Adding the spectators (pad and rest) of a press
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open Lab Bays

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}

variable {ι : Type} [Fintype ι] {I : Lab K} {B : Option ι → Lab K}
  (M : Press I B) (v : Vocalist A p C)

/-- Standard sash on a product. -/
abbrev standard (L N : Lab K) :
    Sash (v.rep.wire L) (v.rep.wire N) (v.rep.wire (L.prod N)) :=
  v.rep.tensIso L N

lemma standard_box (L N : Lab K) (s : v.vox.cuts L) (t : v.vox.cuts N) :
    (standard v L N).box s t = v.rep.fiber.sub.mul s t := by
  rw [KitRep.sub_mul,KitRep.fiber_tensIso]; rfl

namespace Press

abbrev outer := standard v ((pack B).prod M.pad) M.rest

abbrev inner := standard v (pack B) M.pad

/-- Rectangle type. -/
def vaultBox (s : v.vox.cuts (pack B)) (t : v.vox.cuts M.rest) :=
  (M.outer v).box ((M.inner v).box s ⊤) t

abbrev supplement (f : Registrar (hall v.rep B)) :=
  (M.outer v).extend ((M.inner v).extend f)

/-- Actual kernel labels including the unmasked bank. -/
def allCuts (k : M.Cuts v.vox) : PartsCut v.rep B
  | none => ⊥
  | some i => k i

private lemma cancel {L N : Lab K} (e : Gate L N) :
    e.symm.trans e = .refl N := by ext; simp

private lemma act_iff {L N : Lab K} (e : Gate L N) (x y) :
    v.rep.fiber.sub.act e.symm y = x ↔ y = v.rep.fiber.sub.act e x := by
  constructor <;> rintro rfl <;> rw [← Weaver.act_trans]
  · rw [cancel, Weaver.act_refl]
  · rw [show e.trans e.symm = .refl L by ext; simp, Weaver.act_refl]

private lemma mul_top (L N : Lab K) :
    v.rep.fiber.sub.mul (A := L) (B := N) ⊤ ⊤ = ⊤ := by
  rw [← standard_box,Sash.box_top]

lemma cylinder_eq (k : M.Cuts v.vox) (i : ι) :
    M.cylinder k i = M.vaultBox v (cyl v.rep B (some i) (k i)) ⊤ := by
  change v.rep.fiber.sub.act _ (v.rep.fiber.sub.mul _ _) = _
  rw [vaultBox,inner,outer,standard_box,standard_box,cyl_head,Bays.box,act_iff]
  rw [parts,Weaver.act_trans,Weaver.act_prod,Weaver.act_trans,Weaver.act_prod]
  rw [Weaver.act_refl,Weaver.act_refl,
    show outlet B i = hatch B (some i) from rfl,← Weaver.act_trans]
  rw [cancel,Weaver.act_refl]
  rw [Weaver.act_assoc,Weaver.act_assoc,mul_top,mul_top]

lemma denom_eq (k : M.Cuts v.vox) :
    M.denom k = M.vaultBox v (curtain v.rep B (M.allCuts v k)) ⊤ := by
  have eq : curtain v.rep B (M.allCuts v k) =
      Finset.univ.sup fun i => cyl v.rep B (some i) (k i) := by
    unfold curtain
    apply le_antisymm
    · refine Finset.sup_le ?_
      rintro (_|i) _
      · rw [allCuts,cyl_bot]; exact bot_le
      · exact Finset.le_sup (f := fun i => cyl v.rep B (some i) (k i)) (Finset.mem_univ i)
    · exact Finset.sup_le fun i _ =>
        Finset.le_sup (f := fun i => cyl v.rep B i (M.allCuts v k i)) (Finset.mem_univ (some i))
  unfold denom
  rw [eq,vaultBox,Sash.fin_box,Sash.fin_box]
  exact congrArg Finset.univ.sup (funext fun i => cylinder_eq ..)

variable (h : Simple v.rep)
  {s l : v.vox.cuts (pack B)} {t : v.vox.cuts M.rest}
  {f : Registrar (hall v.rep B)} {H w u a b p' ε : ℝ}

include h

private lemma rank_pad (hs : rk s ≤ w) :
    rk ((M.inner v).box s ⊤) ≤ w*1 := by
  rw [Sash.rk_box,h]
  simpa

lemma supplement_deal (hs : rk s ≤ w) (ht : rk t ≤ u)
    (d : f.Deal H s p' a b (ε*w)) :
    (M.supplement v f).Deal H (M.vaultBox v s t) p' a b (ε*(w*u)) := by
  rw [← mul_one w]
  exact (M.outer v).box_deal ((M.inner v).box_deal d ⊤ hs (h _).le)
    t (M.rank_pad v h hs) ht

lemma supplement_blackout (hs : rk s ≤ w) (ht : rk t ≤ u)
    (d : Blackout (genRed H s) (genRed H l) a (ε*w)) :
    Blackout (genRed H (M.vaultBox v s t)) (genRed H (M.vaultBox v l ⊤))
      a (ε*(w*u)) := by
  rw [← mul_one w]
  exact (M.outer v).box_blackout_idle ((M.inner v).box_blackout_idle d ⊤ hs (h _).le)
    t (M.rank_pad v h hs) ht

variable {α : Type*} [Fintype α] {s : α → v.vox.cuts (pack B)} {t : α → v.vox.cuts M.rest}

lemma supplement_secure (hs : ∀ i, rk (s i) ≤ w) (ht : ∀ i, rk (t i) ≤ u)
    (q : f.Secure H s l (ε*w)) (he : 0 ≤ ε*w) :
    (M.supplement v f).Secure H (fun i => M.vaultBox v (s i) (t i))
      (M.vaultBox v l ⊤) (ε*(w*u)) := by
  rw [← mul_one w]
  apply (M.outer v).pair_secure _ _ (by simpa) (fun i => M.rank_pad v h (hs i)) ht
  exact (M.inner v).pair_secure _ q he hs (fun _ => (h _).le)

omit h

/-- Intersection of the full cylinder cuts. -/
lemma vaultBox_inf (H : ℝ) (s : PartsCut v.rep B) (t : v.vox.cuts M.rest) :
    genRed H (M.vaultBox v (mat v.rep B s) t) =
      (Finset.univ.inf fun i => genRed H (M.vaultBox v (cyl v.rep B i (s i)) ⊤)) ⊓
      genRed H (M.vaultBox v ⊤ t) := by
  unfold vaultBox
  rw [Sash.inf_pair, Sash.box_top]
  have e (x) : genRed H ((M.outer v).box ((M.inner v).box x ⊤) ⊤) =
      (M.outer v).roof ((M.inner v).roof (genRed H x)) := by
    rw [Sash.red_box,Sash.red_box,genRed_top,genRed_top]; rfl
  simp_rw [e]
  congr 1
  rw [red_mat]
  generalize (Finset.univ : Finset (Option ι)) = J
  induction J using Finset.cons_induction with
  | empty => simp [Sash.roof]
  | cons i I h ih => rw [Finset.inf_cons,Finset.inf_cons,Sash.roof_inf,Sash.roof_inf,ih]

end Press
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
