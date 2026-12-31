module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Sky
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Combining relation budgets
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight.Sky

open scoped Ac ZeroObject
open Pair _root_.CategoryTheory Limits

variable {ι : Type} {C D : TriCat.{0}} {E : Ac.{0}}
    {s : Sky ι D E} {X Y : D} {a a' : ι → ℚ}

lemma Lit.mono (h : s.Lit a X) (e : a ≤ a') : s.Lit a' X :=
  fun _ i => h (e.trans i)

lemma Left.nonpos (h : Left a) : a ≤ 0 := fun i => (h i).le

lemma Bright.lit (h : s.Bright X) : s.Lit 0 X :=
  let ⟨_,l,h⟩ := h
  h.mono l.nonpos

lemma Lit.of_iso (h : s.Lit a X) (e : X ≅ Y) : s.Lit a Y :=
  fun _ hx _ hj => (h hx hj).of_iso (obsIso _ e.symm _)

variable [Abel E] [Measured E] {F : C ⥤ D}
    {V : C} {T : D} {g : F.obj V ⟶ T} {b c : ℝ}

lemma Generates.mono {B : ℕ → D} {q : ∀ n, B n ⟶ T}
    (h : s.Generates a q) (e : a ≤ a') : s.Generates a' q :=
  ⟨fun n => (h.source n).mono e,h.target.mono e,
    fun _ i => h.generates (e.trans i)⟩

lemma Relates.mono (h : s.Relates F g b) (e : b ≤ c) :
    s.Relates F g c := by
  intro ε hε
  obtain ⟨U,r,l,k,f⟩ := h ε hε
  exact ⟨U,r,l,k,f.trans (by gcongr)⟩

lemma relates_of_add (h : ∀ ε, 0 < ε → s.Relates F g (b+ε)) :
    s.Relates F g b := by
  intro ε hε
  obtain ⟨U,r,l,k,f⟩ := h (ε/2) (by positivity) (ε/2) (by positivity)
  exact ⟨U,r,l,k,by linarith only [f]⟩

lemma Relates.post {Z : D} (h : s.Relates F g b) (f : T ⟶ Z) :
    s.Relates F (g ≫ f) b := by
  intro ε hε
  obtain ⟨U,r,l,k,i⟩ := h ε hε
  exact ⟨U,r,l,by rw [← Category.assoc, k, zero_comp],i⟩

variable (p : s.Path F)
include p

lemma Path.combine {I : Type} {U : I → C} (r : ∀ i, U i ⟶ V)
    (l : ∀ i, s.Lit 0 (F.obj (U i))) (k : ∀ i, F.map (r i) ≫ g = 0)
    (t : Finset I) :
    ∃ B, ∃ R : B ⟶ V,
      s.Lit 0 (F.obj B) ∧ F.map R ≫ g = 0 ∧
      ∀ i ∈ t, ∃ j, j ≫ R = r i := by
  classical
  let := p.exact.additive
  induction t using Finset.induction with
  | empty =>
      refine ⟨0, 0, ?_, by simp, by simp⟩
      intro x _ j _
      have h := p.exact.isZero (isZero_zero _)
      have z : IsZero (D.shift (F.obj 0) j) :=
        TriCat.shift_ind (p := fun n => IsZero (D.shift (F.obj 0) n))
          (by simpa) (fun n => (D.susp_shift _ n).isZero_iff.symm) _
      exact (s.test x).map_isZero (z.eq_of_src _ _)
  | @insert i t _ ih =>
      obtain ⟨B,R,m,o,f⟩ := ih
      refine ⟨U i ⊞ B, biprod.desc (r i) R, ?_, ?_, ?_⟩
      · intro x h j e
        exact (p.cohom x).obs_zero_mid ((C.biprod_tri ..).ext.map p.exact) (l i h e) (m h e)
      · rw [biprod.desc_eq, F.map_add, Preadditive.add_comp,
            F.map_comp, F.map_comp, Category.assoc, Category.assoc, k, o]
        simp
      · intro i' hi
        rcases Finset.mem_insert.mp hi with eq | hm
        · subst i'
          exact ⟨biprod.inl, by simp⟩
        · obtain ⟨j,h⟩ := f i' hm
          exact ⟨j ≫ biprod.inr, by simp [h]⟩

omit p in
private lemma rk_sum {U W : E} {I : Type} (t : Finset I) (f : I → Mor U W) :
    (len E).rk (∑ i ∈ t, f i) ≤ ∑ i ∈ t, (len E).rk (f i) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ((len E).rk_add_le ..).trans (by gcongr)

/-- Sum the liabilities along a presentation split on the right. -/
lemma Path.collect {I : Type} [Fintype I] {U : I → C}
    (r : ∀ i, U i ⟶ V) (u : ∀ i, V ⟶ U i) (id : ∑ i, u i ≫ r i = 𝟙 V)
    (fee : I → ℝ) (h : ∀ i, s.Relates F (F.map (r i) ≫ g) (fee i)) :
    s.Relates F g (∑ i, fee i) := by
  intro ε hε
  let δ := ε / (Fintype.card I + (1:ℝ))
  have hp : 0 < δ := by unfold δ; positivity
  choose A f l k rank using fun i => h i δ hp
  obtain ⟨B,R,m,o,pieces⟩ := p.combine (fun i => f i ≫ r i) l
    (g := g) (fun i => by rw [F.map_comp, Category.assoc, k]) Finset.univ
  refine ⟨B,R,m,o,?_⟩
  let t := p.exact.af.seq (s.test 0)
  let S := (t.onTri R).range
  change len E (t.sample V) ≤ (len E).sb S + _ + _
  have hcol i : (len E).rk ((t.onTri (u i ≫ r i)) ≫ₐ S.proj) ≤ fee i + δ := by
    rw [AF.onTri_comp, Mor.seq_assoc]
    apply le_trans ((len E).rk_seq_le_right ..)
    have h0 : t.onTri (f i) ≫ₐ t.onTri (r i) ≫ₐ S.proj = 0 := by
      obtain ⟨j,h⟩ := pieces i (Finset.mem_univ _)
      rw [← Mor.seq_assoc, ← AF.onTri_comp, ← h, AF.onTri_comp, Mor.seq_assoc]
      have hR : t.onTri R ≫ₐ S.proj = 0 := (t.onTri R).seq_range_proj
      rw [hR, Mor.seq_zero]
    have h := rank i
    change len E (t.sample (U i)) ≤ (len E).rk (t.onTri (f i)) + _ + _ at h
    linarith only [h,(len E).rk_add_le_of_seq_zero h0]
  have teq : ∑ i, t.onTri (u i ≫ r i) = aid (t.sample V) := by
    have he : ∑ i, C.packMor (u i ≫ r i) = aid (C.pack V) := id
    exact (t.map_sum ..).symm.trans (by rw [he, t.map_aid])
  have deficit : (len E).rk S.proj ≤ ∑ i, (fee i + δ) := by
    rw [← Mor.aid_seq S.proj, ← teq, Mor.sum_seq]
    exact (rk_sum ..).trans (Finset.sum_le_sum fun i _ => hcol i)
  rw [(len E).rk_proj, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at deficit
  have budget : (Fintype.card I + (1:ℝ)) * δ = ε :=
    mul_div_cancel₀ ε (by positivity)
  linarith only [budget,hp,deficit,(len E).sb_add_quot S]

end OAI.NumberTheory.Langlands.LatticeModifications.Flight.Sky
