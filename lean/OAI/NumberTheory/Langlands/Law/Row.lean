module

public import OAI.NumberTheory.Langlands.Carry

/-!
# The row projection certificate

For a test D in X ⊗ a, the row maps to Y ⊗ a (a battery on X is
also involved). It is optimal with a certificate I ≤ a (a further
battery on a is allowed): row loses no more than the excess input
length on I over capacity there.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Row

open CategoryTheory.Langlands
open scoped Ac

variable {A : Ac.{0}} [Tensor A] [Abel A]
variable {X Y W a b : A}

abbrev boost (D : Sb (X ⊗ₒ a)) (W : A) : Sb ((X ⊗ₒ W) ⊗ₒ a) :=
  (tRight W).subVia (tSwapRight _ _ _) D

abbrev inflate (D : Sb (X ⊗ₒ a)) (T : A) : Sb (X ⊗ₒ (a ⊗ₒ T)) :=
  (tRight T).subVia (tAssoc _ _ _) D

def seat (D : Sb (X ⊗ₒ a)) (I : Sb a) :=
  D ⊓ (tLeft X).sub I

variable [Measured A]

/-- Length inside a coefficient slice. -/
def ap (D : Sb (X ⊗ₒ a)) (I : Sb a) := (len A).sb (seat D I)

def miss (f : Mor X Y) (D : Sb (X ⊗ₒ a)) := (len A).sb (D ⊓ (f ▷ₐ a).ker)

def Certified (f : Mor (X ⊗ₒ W) Y) : Prop :=
  ∀ {a} (D : Sb (X ⊗ₒ a)), ∃ (T : A) (I : Sb (a ⊗ₒ T)), len A T = 1 ∧
    miss f (boost D W) ≤ ap (inflate D T) I - len A Y * (len A).sb I

def Supply (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] : Prop :=
  ∀ X Y : A, ∃ (W : A) (f : Mor (X ⊗ₒ W) (Y ⊗ₒ W)), len A W = 1 ∧ Certified f

theorem miss_eq (f : Mor X Y) (D : Sb (X ⊗ₒ a)) :
    miss f D = (len A).sb D - (len A).sb ((f ▷ₐ a).push D) :=
  eq_sub_of_add_eq' ((len A).sb_push_add _ _)

theorem miss_nonneg (f : Mor X Y) (D : Sb (X ⊗ₒ a)) : 0 ≤ miss f D :=
  (len A).nonneg _

variable [TensorMeasured A]

omit [Abel A] [Measured A] [TensorMeasured A] in
theorem boost_carry (g : Mor a b) (X W : A) :
    (tRight W).Carries (tSwapRight _ _ _) (tSwapRight _ _ _) (X ◁ₐ g) ((X ⊗ₒ W) ◁ₐ g) := by
  have h := tSwapRight_nat (aid X) g (aid W)
  rw [tMap_aid] at h
  exact h

omit [Abel A] [Measured A] [TensorMeasured A] in
theorem inflate_carry (f : Mor X Y) (a T : A) :
    (tRight T).Carries (tAssoc _ _ _) (tAssoc _ _ _) (f ▷ₐ a) (f ▷ₐ (a ⊗ₒ T)) := by
  have h := tAssoc_nat f (aid a) (aid T)
  rw [tMap_aid] at h
  exact h

variable (D : Sb (X ⊗ₒ a)) (I : Sb a)

theorem len_boost (W : A) :
    (len A).sb (boost D W) = len A W * (len A).sb D :=
  (tRight_scales W).len_subVia ..

theorem ap_le :
    ap D I ≤ len A X * (len A).sb I := by
  rw [← (tLeft_scales X).sb_mul]
  exact (len A).sb_mono inf_le_right

theorem ap_pull :
    ap D I = (len A).sb ((X ◁ₐ I.incl).pull D) := by
  have m : (X ◁ₐ I.incl).Monic := (tLeft_exact X).map_monic I.incl_monic
  rw [← (len A).sb_push_monic m,Mor.push_pull]
  rfl

theorem ap_push :
    ap D I = (len A).sb D - (len A).sb ((X ◁ₐ I.proj).push D) := by
  have e : (tLeft X).sub I = (X ◁ₐ I.proj).ker :=
    (tLeft_exact X).sub_eq_ker_proj I
  rw [ap,seat,e]
  exact eq_sub_of_add_eq' ((len A).sb_push_add _ _)

theorem ap_boost (W : A) :
    ap (boost D W) I = len A W * ap D I := by
  rw [ap_pull,ap_pull,boost,
    ← (boost_carry ..).subVia_pull (tRight_exact W),(tRight_scales W).len_subVia]

theorem miss_inflate (f : Mor X Y) (T : A) :
    miss f (inflate D T) = len A T * miss f D := by
  rw [miss_eq,miss_eq,inflate,
    ← (inflate_carry ..).subVia_push (tRight_exact T),
    (tRight_scales T).len_subVia,(tRight_scales T).len_subVia,mul_sub]

theorem Certified.ker {f : Mor (X ⊗ₒ W) Y} (h : Certified f) (w : len A W = 1)
    (l : len A Y ≤ len A X) :
    (len A).sb f.ker = len A X - len A Y := by
  have lo := (len A).ker_add_rk f
  rw [len_tObj,w,mul_one] at lo
  apply le_antisymm _ (by linarith only [lo,(len A).rk_le_tgt f])
  let u := tUnit A
  obtain ⟨T,J,t,k⟩ := h (⊤ : Sb (X ⊗ₒ u))
  have e : (f ▷ₐ u).ker = (tRight u).sub f.ker :=
    ((tRight_exact u).sub_ker f).symm
  rw [boost,AF.subVia_top,miss,top_inf_eq,e,(tRight_scales u).sb_mul,len_tUnit,one_mul] at k
  refine (k.trans (sub_le_sub_right (ap_le ..) _)).trans ?_
  rw [← sub_mul]
  apply mul_le_of_le_one_right (sub_nonneg.mpr l)
  exact ((len A).sb_le J).trans (by rw [len_tObj,len_tUnit,t,mul_one])

theorem miss_quot (f : Mor X Y) :
    miss f ((X ◁ₐ I.proj).push D) = miss f D - ap D I + ap ((f ▷ₐ a).push D) I := by
  rw [miss_eq,miss_eq,ap_push,ap_push,← Mor.seq_push,← Mor.seq_push,wl_seq_wr,wr_seq_wl]
  ring

theorem exact_tail (f : Mor X Y)
    (e : miss f D ≤ ap D I - len A Y * (len A).sb I) :
    (tLeft Y).sub I ≤ (f ▷ₐ a).push D ∧ miss f ((X ◁ₐ I.proj).push D) = 0 := by
  let E := (f ▷ₐ a).push D
  have m : miss f ((X ◁ₐ I.proj).push D) = miss f D - ap D I + ap E I := miss_quot ..
  have n := miss_nonneg f ((X ◁ₐ I.proj).push D)
  have eq : ap E I = len A Y * (len A).sb I :=
    le_antisymm (ap_le ..) (by linarith only [m,n,e])
  constructor
  · apply inf_eq_right.mp
    apply (len_faithful A).sb_eq inf_le_right
    rw [(tLeft_scales Y).sb_mul]
    exact eq
  · linarith only [m,n,e,eq]

theorem ap_of_miss_zero (f : Mor X Y) (h : miss f D = 0) :
    ap D I ≤ len A Y * (len A).sb I := by
  -- Compare loss on quotient.
  let E := (f ▷ₐ a).push D
  have m : miss f ((X ◁ₐ I.proj).push D) = miss f D - ap D I + ap E I := miss_quot ..
  linarith only [m,h,miss_nonneg f ((X ◁ₐ I.proj).push D),ap_le E I]

end OAI.NumberTheory.Langlands.Law.Row
