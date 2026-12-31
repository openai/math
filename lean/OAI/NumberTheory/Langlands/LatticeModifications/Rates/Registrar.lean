module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Panes
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Blackout
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayTensor
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Rectangular bookkeeping

A registrar is a physical billing arrow. Either low or high fee
estimates in an individual register (potentially many different
estimates on the same sample), annihilating a screen, blackouts,
or pardon estimates: these all tensor without further cost. Writing
costs as a multiple of an upper bound on mass, the coefficients
simply add.

`Secure`: protecting screens with little loss on support.
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open Depths

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {X Y Z : FB C} {H : ℝ}

/-- A billing map with unspecified target. -/
structure Registrar (X : FB C) where
  out : FB C
  f : Mor X out

namespace Registrar

variable (f : Registrar X)

abbrev winMap (H : ℝ) := (win H).map f.f

/-- Rectangular image through the window. -/
def image (H : ℝ) (s : Strip X) := (f.winMap H).push (genRed H s)

lemma cap (H : ℝ) (s : Strip X) : thick (f.image H s) ≤ rk s :=
  (thick_push_le ..).trans (thick_genRed ..)

/-- Protection through a window. -/
def Veil (H : ℝ) (k : Strip X) := genRed H k ≤ (f.winMap H).ker

/-- Certifies a fee at expense dust-times-weight (unconditional bound). -/
def Quotes (H : ℝ) (high : Bool) (s : Strip X) (fee expense : ℝ) :=
  match high with
  | false => Sealed (f.image H s) fee expense
  | true => Exhibit H (f.image H s) (rk s) fee expense

variable {f}

lemma veil_bot (f : Registrar X) (H : ℝ) : f.Veil H ⊥ := by simp [Veil]

lemma Quotes.weaken {s : Strip X} {h : Bool} {l ε δ : ℝ}
    (x : f.Quotes H h s l ε) (e : ε ≤ δ) : f.Quotes H h s l δ := by
  cases h
  · exact Sealed.weaken x le_rfl e
  · exact Exhibit.weaken x le_rfl e

def idle (X : FB C) : Registrar X := ⟨X,aid X⟩

lemma idle_quotes (s : Strip X) (H : ℝ) (h : Bool) :
    (idle X).Quotes H h s 0 0 := by
  cases h
  · exact Sealed.free le_rfl le_rfl
  refine ⟨le_rfl,cap ..,?_⟩
  simp only [image,idle,winMap,AF.map_aid,Mor.aid_push,sub_zero]
  rw [through_ker,killed_iff_tau.mp (killed_win H X),Mor.ker_zero,inf_top_eq,rk_genRed,mul_comm]
  simp

end Registrar

namespace Sash

variable (p : Sash X Y Z)

/-- Juxtapose registrars. -/
abbrev pair (f : Registrar X) (g : Registrar Y) : Registrar Z :=
  ⟨_,p.inv ≫ₐ f.f ⊗ₐ g.f⟩

variable {f : Registrar X} {g : Registrar Y}

lemma pair_push (f : Registrar X) (g : Registrar Y)
    (s : Sb (win H X)) (t : Sb (win H Y)) :
    ((p.pair f g).winMap H).push ((p.port H).sub (s.tensor t)) =
      ((f.winMap H).push s).tensor ((g.winMap H).push t) := by
  change ((win H).map (p.inv ≫ₐ f.f ⊗ₐ g.f)).push (((p.port H).hom.push _)) = _
  rw [AF.map_seq,Mor.seq_push]
  change ((f.winMap H) ⊗ₐ (g.winMap H)).push ((p.port H).inv.push _) = _
  rw [← Mor.seq_push (p.port H).hom,IsoA.hom_inv,Mor.aid_push,Sb.push_tensor]

variable {s k : Strip X} {t l : Strip Y}
  {a b ε δ w v : ℝ}

lemma pair_veil (hf : f.Veil H k) (hg : g.Veil H l) :
    (p.pair f g).Veil H (p.blind k l) := by
  rw [Registrar.Veil,red_blind,screens,map_sup,← Mor.pull_bot,← Mor.push_le_iff,
    Mor.push_sup,pair_push,pair_push]
  rw [Registrar.Veil,← Mor.pull_bot,← Mor.push_le_iff,le_bot_iff] at hf hg
  rw [hf,hg,Sb.bot_tensor,Sb.tensor_bot,sup_idem]

lemma pair_image (f : Registrar X) (g : Registrar Y) (s : Strip X) (t : Strip Y) (H : ℝ) :
    (p.pair f g).image H (p.box s t) =
      (f.image H s).tensor (g.image H t) := by rw [Registrar.image,red_box,pair_push]; rfl

lemma pair_quotes {h : Bool} (hf : f.Quotes H h s a (ε*w)) (hg : g.Quotes H h t b (δ*v))
    (hs : rk s ≤ w) (ht : rk t ≤ v) :
    (p.pair f g).Quotes H h (p.box s t) (a+b) ((ε+δ) * (w*v)) := by
  rw [show (ε+δ)*(w*v) = ε*w*v + w*(δ*v) by ring,Registrar.Quotes.eq_def,rk_box,pair_image]
  cases h
  · exact Sealed.tensor hf hg ((f.cap ..).trans hs) ((g.cap ..).trans ht)
  · refine (Exhibit.tensor hf hg).weaken le_rfl ?_
    exact add_le_add (mul_le_mul_of_nonneg_left ht (Exhibit.err hf))
      (mul_le_mul_of_nonneg_right hs (Exhibit.err hg))

lemma box_blackout
    (hf : Blackout (genRed H s) (genRed H k) a (ε*w))
    (hg : Blackout (genRed H t) (genRed H l) b (δ*v))
    (hs : rk s ≤ w) (ht : rk t ≤ v) :
    Blackout (genRed H (p.box s t)) (genRed H (p.blind k l)) (a+b) ((ε+δ) * (w*v)) := by
  rw [show (ε+δ)*(w*v) = ε*w*v + w*(δ*v) by ring,red_box,red_blind]
  exact (hf.tensor hg ((thick_genRed ..).trans hs)
    ((thick_genRed ..).trans ht)).push _

lemma box_pardons {ι : Type*} [Fintype ι] {s : ι → Strip X} {t : ι → Strip Y}
    {k' : Strip X} {l' : Strip Y}
    (hf : Pardons (fun i => genRed H (s i)) (genRed H k) (genRed H k') (ε*w))
    (hg : Pardons (fun i => genRed H (t i)) (genRed H l) (genRed H l') (δ*v))
    (he : 0 ≤ ε*w) (hd : 0 ≤ δ*v) (hs : ∀ i, rk (s i) ≤ w) (ht : ∀ i, rk (t i) ≤ v) :
    Pardons (fun i => genRed H (p.box (s i) (t i))) (genRed H (p.blind k l))
      (genRed H (p.blind k' l')) ((ε+δ) * (w*v)) := by
  refine .via (p.port H).symm ?_
  have e (x) : (p.port H).symm.hom.push ((p.port H).sub x) = x :=
    by
      change (p.port H).inv.push ((p.port H).hom.push _) = _
      rw [← Mor.seq_push,IsoA.hom_inv,Mor.aid_push]
  simp_rw [red_box,red_blind,e,show (ε+δ)*(w*v) = ε*w*v + δ*v*w by ring]
  exact hf.tensor hg he hd (fun i => (thick_genRed ..).trans (hs i))
    (fun i => (thick_genRed ..).trans (ht i))

end Sash

/-- Protection against a kernel, with support trimming and facing a
possibly different screen at the billing map. -/
def Registrar.Secure (f : Registrar X) (H : ℝ)
    {ι : Type*} [Fintype ι] (s : ι → Strip X) (k : Strip X) (ε : ℝ) :=
  ∃ L : Strip X, ∃ U : Sb (win H X),
    Pardons (fun i => genRed H (s i)) (genRed H k) (genRed H L) ε ∧
    U ⊓ genRed H L ≤ (f.winMap H).ker ∧
    ∀ i, gap (genRed H (s i)) U ≤ ε

variable {ι : Type*} [Fintype ι] {s : ι → Strip X} {t : ι → Strip Y} {k : Strip X} {ε : ℝ}

lemma Registrar.Veil.secure {f : Registrar X} {L : Strip X}
    (h : f.Veil H L)
    (hp : Pardons (fun i => genRed H (s i)) (genRed H k) (genRed H L) ε)
    (he : 0 ≤ ε) : f.Secure H s k ε :=
  ⟨_,⊤,hp,inf_le_right.trans h, fun _ => (gap_nonpos.mpr le_top).trans he⟩


namespace Sash

variable (p : Sash X Y Z)

/-- Support cylinder (not necessarily saturated). -/
def roof (U : Sb (win H X)) := (p.port H).sub (U.tensor ⊤)

lemma roof_inf (U V : Sb (win H X)) :
    p.roof (U ⊓ V) = p.roof U ⊓ p.roof V := by
  have h := killed_win H X
  have v := h.epic V.proj_epic
  rw [← V.ker_proj,roof,roof,roof,← map_inf,← tensor_kernel_win _ h v,
    inf_ker_tensor_win h v]

lemma gap_roof (U : Sb (win H X)) (s : Strip X) (t : Strip Y) :
    gap (genRed H (p.box s t)) (p.roof U) ≤ gap (genRed H s) U * rk t := by
  rw [red_box]
  refine ((p.port H).hom.gap_push ..).trans ?_
  refine (gap_anti_right (Sb.tensor_mono le_rfl (le_top (a := genRed H t))) _).trans ?_
  exact (gap_tensor _ _ _ (killed_win ..)).trans
    (mul_le_mul_of_nonneg_left (thick_genRed ..) (gap_nonneg ..))

lemma pair_secure {f : Registrar X} (g : Registrar Y) {w v : ℝ}
    (h : f.Secure H s k (ε*w)) (he : 0 ≤ ε*w)
    (hs : ∀ i, rk (s i) ≤ w) (ht : ∀ i, rk (t i) ≤ v) :
    (p.pair f g).Secure H (fun i => p.box (s i) (t i)) (p.box k ⊤) (ε*(w*v)) := by
  obtain ⟨L,U,P,K,G⟩ := h
  refine ⟨p.box L ⊤,p.roof U,?_,?_,?_⟩
  · rw [← blind_bot,← blind_bot,← add_zero ε]
    apply p.box_pardons P _ he _ hs ht
    · rw [zero_mul]; exact .basic (gap_nonpos.mpr le_rfl)
    · rw [zero_mul]
  · rw [red_box,genRed_top]
    change _ ⊓ p.roof (genRed H L) ≤ _
    rw [← roof_inf,roof,← Mor.pull_bot,← Mor.push_le_iff,pair_push]
    rw [← Mor.pull_bot,← Mor.push_le_iff,le_bot_iff] at K
    rw [K,Sb.bot_tensor]
  · intro i
    rw [← mul_assoc]
    exact (gap_roof ..).trans
      (mul_le_mul (G i) (ht i) ((len _).sb_nonneg _) he)

private lemma sup_render {κ : Type*} (U : Sb (win H X)) (V : κ → Sb (win H Y))
    (I : Finset κ) :
    (p.port H).sub (U.tensor (I.sup V)) =
      I.sup fun i => (p.port H).sub (U.tensor (V i)) := by
  induction I using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => rw [Finset.sup_cons,Finset.sup_cons,Sb.tensor_sup,map_sup,ih]

/-- Splitting under common support. Combining protections against many
bank cylinders despite possible cooperation between cylinders. -/
lemma protect {κ : Type*} (U : Sb (win H X)) (j : κ → Strip X) (k : κ → Strip Y)
    (I : Finset κ) {L : Strip Y}
    (hu : ∀ i ∈ I, U ≤ genRed H (j i))
    (barrier : genRed H L = I.sup (fun i => genRed H (k i)))
    {V : Sb (win H Z)} (kill : ∀ i ∈ I, genRed H (p.box (j i) (k i)) ≤ V) :
    p.roof U ⊓ genRed H (p.box ⊤ L) ≤ V := by
  rw [roof,red_box,genRed_top,← map_inf,← tensor_genRed,barrier,sup_render]
  refine Finset.sup_le fun i hi => le_trans ?_ (kill i hi)
  rw [red_box]
  exact (p.port H).sub.monotone (Sb.tensor_mono (hu i hi) le_rfl)

end Sash
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
