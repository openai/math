module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.RecordWard
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar.Slices
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Frame.Pockets
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AbelRat
import Mathlib.Algebra.Module.BigOperators
import OAI.NumberTheory.Langlands.BiproConcrete

/-! # Relation transport under realization -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar
open Frame
open scoped Ac

variable {E D : Ac.{0}} {T : E} {J K L : Type} [Fintype J] [Fintype K] [Fintype L]
  (F : Frame T J)

def op (s : K → J → Bool) : Mor F.Z F.X :=
  ∑ k, F.h ≫ₐ F.sign (s k)

variable [Abel E] (s : K → J → Bool) (t : L → J → Bool)

lemma rel_eq :
    F.rel s t = (bip.map F.z F.z).push (bip.desc (op F s) (op F t)).ker := by
  rw [bip.desc, op, op, Mor.seq_sum, Mor.seq_sum]
  rfl

lemma mem_rel (x y : El T) :
    bip.pair x y ∈ F.rel s t ↔
    ∃ z w, F.z z = x ∧ F.z w = y ∧ op F s z + op F t w = 0 := by
  rw [rel_eq, Mor.mem_push]
  constructor
  · rintro ⟨v,h,e⟩
    exact ⟨_,_, by simpa [bip.map] using congrArg (fun z => bip.fst.act z) e,
      by simpa [bip.map] using congrArg (fun z => bip.snd.act z) e, by simpa using h⟩
  · rintro ⟨z,w,rfl,rfl,h⟩; exact ⟨bip.pair z w, by simpa, by simp [bip.map]⟩

lemma rel_reindex {K' L' : Type} [Fintype K'] [Fintype L'] (e : K' ≃ K) (e' : L' ≃ L) :
    F.rel (fun i => s (e i)) (fun i => t (e' i)) = F.rel s t := by
  rw [rel_eq, rel_eq]
  unfold op
  rw [Equiv.sum_comp e (fun i => F.h ≫ₐ F.sign (s i)),
    Equiv.sum_comp e' (fun i => F.h ≫ₐ F.sign (t i))]

attribute [local instance_reducible] Frame.on

omit [Abel E] in
lemma op_on (G : AF E D) {U : D} (u : IsoA (G T) U) :
    op (F.on G u) s = G.map (op F s) := by
  simp only [op, sign, on, AF.map_sum, AF.map_seq]
  congr 1; funext k; congr 2
  funext j; split <;> simp

lemma rel_on [Abel D] {G : AF E D} (hg : G.Exact) {U : D} (u : IsoA (G T) U) :
    (F.on G u).rel s t =
    (bip.lift (G.map ((F.rel s t).incl ≫ₐ bip.fst) ≫ₐ u.hom)
      (G.map ((F.rel s t).incl ≫ₐ bip.snd) ≫ₐ u.hom)).range := by
  have he (R : Sb (bip T T)) :
      bip.lift (G.map (R.incl ≫ₐ bip.fst) ≫ₐ u.hom) (G.map (R.incl ≫ₐ bip.snd) ≫ₐ u.hom) =
        G.map R.incl ≫ₐ (G.bipIso T T).hom ≫ₐ bip.map u.hom u.hom := by
    apply bip.ext_in <;> simp
  rw [he, Mor.range_seq]
  change _ = Mor.push _ (G.sub (F.rel s t))
  rw [rel_eq, op_on, op_on, ← AF.bipIso_desc, Mor.ker_seq, ← IsoA.push_eq_pull,
    rel_eq, hg.sub_push, hg.sub_ker, ← Mor.seq_push, ← Mor.seq_push, ← Mor.seq_assoc (G.map _),
    AF.bipIso_natural, Mor.seq_assoc, bip.map_seq_map]
  rfl

/-- A selector on one object. -/
structure Picks (R : Sb (bip T T)) (p q : Mor T T) : Prop where
  mem (x) : bip.pair (p x) (q x) ∈ R
  fix {x y} : bip.pair x y ∈ R → p x = x

open Recording

variable [Tensor E] {I : Type} {A : Room I E}

lemma picks_of_selects {R p q} (h : A.Selects R p q) (i j) :
    Picks (R i j) (p i j) (q i j) where
  mem x := h.mem i j ⟨x,by simp⟩
  fix {x y} hxy := by
    obtain ⟨z,hz⟩ := Sb.mem_iff.mp hxy
    simpa [hz] using congrArg (fun f => Mor.act f z) (h.fixes i j)

/-- Exact, cheap selectors of requested relations. -/
def Answers (m : Motion I E) (μ : ℝ) (F : (i j : I) → Frame (A.pair i j) J)
    (H : Set (J → Bool)) (n : ℕ) : Prop :=
  ∀ {K L : Type} [Fintype K] [Fintype L],
    Fintype.card K ≤ n → Fintype.card L ≤ n →
    ∀ (s : I → K → J → Bool) (t : I → L → J → Bool),
      (∀ i k, s i k ∈ H) → (∀ i k, t i k ∈ H) →
      ∃ p q, m.shear A p ≤ μ ∧ m.shear A q ≤ μ ∧
        ∀ i j, Picks ((F i j).rel (s i) (t i)) (p i j) (q i j)

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar

end
end

/-! # Masking equations with sums of signs -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar
open Recording Frame
open scoped Ac

variable {E : Ac.{0}} [Abel E] {T : E} {J K : Type} [Fintype J] [Fintype K]
  {F : Frame T J} (v : F.Valid)

include v

lemma parts_zero (x : El F.X) : x = 0 ↔ ∀ j, F.e j x = 0 := by
  refine ⟨by rintro rfl; simp, fun h => ?_⟩
  rw [← Mor.aid_apply x, ← v.total]
  simp [Mor.sum_apply, h]

lemma sign_part (d : J → Bool) (x : El F.X) (j : J) :
    F.e j (F.sign d x) = zsign (d j) • F.e j x := by
  rw [← Mor.seq_apply, sign, Mor.sum_seq, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · cases d j <;> simp [v.idem]
  · intro k _ h; split <;> simp [v.diff h]

variable (s : K → J → Bool)

lemma op_part (j : J) (z : El F.Z) :
    F.e j (op F s z) = coef s j • F.e j (F.h z) := by
  simp [op, Mor.sum_apply, Mor.map_sum, sign_part v, coef, Finset.sum_smul]

variable {s} {U : Set J} (hs : ∀ j, coef s j = 0 ↔ j ∈ U)
include hs

lemma mask_zero [QLinear E] (z : El F.Z) :
    op F s z = 0 ↔ F.z z ∈ F.pocket U := by
  rw [parts_zero v, v.pocket_mem]
  refine forall_congr' fun j => ?_
  rw [op_part v, smul_eq_zero, hs]
  exact (or_iff_not_imp_left)

variable {p q : Mor T T}

lemma pick_project [QLinear E] (h : Picks (F.rel s (Empty.elim)) p q) :
    (∀ x, p x ∈ F.pocket U) ∧ ∀ x ∈ F.pocket U, p x = x := by
  constructor
  · intro x
    obtain ⟨z,w,hz,-,he⟩ := (mem_rel ..).mp (h.mem x)
    rw [← hz, ← mask_zero v hs]
    simpa [op] using he
  · intro x hx
    obtain ⟨z,rfl⟩ := v.pocket_le _ hx
    apply h.fix (y := F.z 0)
    exact (mem_rel ..).mpr ⟨z,0,rfl,rfl, by simp [mask_zero v hs, hx]⟩

private lemma mask_signed (z : El F.Z) (V : Set J) (hz : F.z z ∈ F.pocket V)
    {d : J → Bool} {c : Bool} (hd : ∀ j ∈ V, j ∉ U → d j = c) :
    op F (fun k j => s k j ^^ (d j ^^ true)) z + op F s (if c then -z else z) = 0 := by
  rw [parts_zero v]
  intro j
  rw [Mor.map_add, op_part v, op_part v, coef_xor s (fun j => d j ^^ true)]
  by_cases hu : j ∈ U
  · simp [(hs j).mpr hu]
  by_cases hv : j ∈ V
  · rw [hd j hv hu]
    cases c <;> simp
  · have := (v.pocket_mem ..).mp hz j hv
    cases c <;> simp [this]

lemma pick_signed [QLinear E] (d : J → Bool)
    (h : Picks (F.rel (fun k j => s k j ^^ (d j ^^ true)) s) p q)
    (V : Set J) (c : Bool) (hd : ∀ j ∈ V, j ∉ U → d j = c)
    {x} (hx : x ∈ F.pocket V) :
    q x - (if c then -x else x) ∈ F.pocket U := by
  obtain ⟨z,rfl⟩ := v.pocket_le _ hx
  have he := mask_signed v hs z V hx hd
  have hf := h.fix ((mem_rel ..).mpr ⟨_,_,rfl,rfl,he⟩)
  have hm := h.mem (F.z z)
  rw [hf] at hm
  obtain ⟨y,w,hy,hw,he'⟩ := (mem_rel ..).mp hm
  obtain rfl := v.monic hy
  have hh : F.z (w - if c then -y else y) ∈ F.pocket U := by
    rw [← mask_zero v hs, Mor.map_sub, sub_eq_zero]
    exact add_left_cancel (he'.trans he.symm)
  rw [← hw]
  cases c <;> simpa using hh

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar
