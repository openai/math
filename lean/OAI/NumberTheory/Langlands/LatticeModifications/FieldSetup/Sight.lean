module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ordered
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Palette

/-!
# Shutter pose

Read vertices within the shutter period without turns. Vertex indices and
powers here are donor-independent at literal times.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Sight

open Digit Set

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  (a : S.QuakeShape) (s : Bool) (p : Nat.Primes) (d : S.Dial)

def std := d.std (a.arr s).step
def dual := d.dual (a.arr s).step

structure Cut (hi : ℝ) : Prop extends Cursor.Ready (a.arr s) p d where
  span : hi ≤ shutter + logP p
  lo (i) : shutter ≤ d.t₁ i
  end_ (i) : d.t₃ i ≤ hi
  mid (i) : d.t₂ i ∈ Icc shutter hi
  extra (i) : d.extra (.inl i) ∈ Icc shutter hi

lemma cut_of_dial (t : S.clock.Color) (w : S.clock.Variant) :
    ∃ hi : ℝ, ∀ (p : Nat.Primes) (_ : S.Scope p),
      S.clock.Strict (a.order s) t →
      (∀ i, t i ∈ Icc shutter (shutter + logP p)) →
      Cut a s p (S.dial t w) hi := by
  let T := insert shutter (range t)
  refine ⟨sSup T, fun p l ht h => ?_⟩
  have hb : shutter + logP p ∈ upperBounds T := by
    rintro x (rfl | ⟨i,rfl⟩)
    · exact le_add_of_nonneg_right (logP_pos _).le
    · exact (h i).2
  have hi := csSup_le (show T.Nonempty from ⟨_,mem_insert _ _⟩) hb
  have ih i : t i ∈ Icc shutter (sSup T) :=
    ⟨(h i).1,le_csSup ⟨_,hb⟩ (mem_insert_of_mem _ (mem_range_self _))⟩
  have hz i j : (S.dial t w).color ⟨.inl i,j⟩ ∈ Icc shutter (sSup T) := by
    rw [color_eq_variant]
    obtain ⟨k,l,hk,hl⟩ := S.clock.leg_variant_sandwich t w i j
    exact ⟨(ih _).1.trans hk,hl.trans (ih _).2⟩
  have hx : S.clock.Strict (a.order s) (S.dial t w).color := by
    rw [color_eq_variant]
    exact ht.variantColor w
  refine ⟨⟨fun i => ?_,?_,fun i j => ?_,fun i => ?_⟩,hi,
    fun i => (hz ..).1,fun i => (hz ..).2,fun i => hz .., fun i => ?_⟩
  · exact (hx.basic.mono _ (show 1 < (3 : Fin 5) by decide)).le
  · exact List.pairwise_iff_get.mpr fun i j h => (List.pairwise_iff_get.mp hx.pairwise i j h _ _).le
  · exact (hz ..).2.trans (hi.trans (add_le_add_left (hz ..).1 _))
  · exact ⟨(hx.basic.mono _ (show 0 < (1 : Fin 2) by decide)).le,
      sub_le_iff_le_add'.mp ((hx.basic.aux i).le.trans l.cap_ok)⟩
  · rcases w with _|⟨_|⟨j,b⟩⟩
    · exact hz ..
    · exact hz ..
    rw [extra_eq]
    split
    · subst j
      have h1 : 0 < S.clock.slack t (S.clock.onset (.inl i)) :=
        ht.basic.slack_pos (by exact Nat.zero_lt_succ _) (by exact Nat.lt_succ_of_le (show 2 ≤ 4 by decide))
      obtain ⟨hl,hy,hu,-⟩ := ClockData.extraTime_chain h1
      have h2 := (ih _).1.trans hl.le
      have h3 := hu.le.trans (ih ⟨.inl i,(2 : Fin 5)⟩).2
      cases b
      · exact ⟨h2,hy.le.trans h3⟩
      · exact ⟨h2.trans hy.le,h3⟩
    · exact ih _

def vertex (t : S.Leg → ℝ) (v : ℝ) : (a.profile s).Vertex :=
  Cursor.vertex (a.arr s) (fun i => t i < v)

lemma vertex_step (t : S.Leg → ℝ) (j : ℝ) :
    Langlands.Step (fun v => vertex a s t (v+j)) := by
  refine ⟨_,finite_range (fun i => t i - j),fun v _ v' _ h => congrArg (Cursor.vertex _) ?_⟩
  funext i
  apply propext
  rw [← not_le,← not_le,← le_sub_iff_add_le,← le_sub_iff_add_le]
  exact not_congr (h _ (mem_range_self i))


lemma after_slot (u : ℝ) (k : ℤ) (hk : after p shutter u = k)
    {r} (hr : r ∈ Icc shutter (shutter + logP p)) :
    after p r u = if r < u + k*logP p then k else k+1 := by
  obtain ⟨hl,hh⟩ := (after_eq _).mp hk
  rw [after_eq,mem_Ioc]
  rcases hr with ⟨hr1,hr2⟩
  split
  · exact ⟨by assumption,hh.trans (add_le_add_left hr1 _)⟩
  · push_cast
    constructor <;> linarith

namespace Cut

variable {a s p d} {hi : ℝ} (h : Cut a s p d hi)
include h

def Timed (d : S.Dial) (t : S.Leg → ℝ) :=
  ∀ i, t i ∈ Icc (d.t₁ i) (d.t₃ i)

lemma std_timed : Timed d (std a s d) := by
  intro i; unfold std Dial.std; split <;> simp [h.leg]

lemma dual_timed : Timed d (dual a s d) := by
  intro i; unfold dual Dial.dual; split <;> simp [h.leg]

lemma before {t} (ht : Timed d t) (u) (i : (a.profile s).Leg) :
    i.val < (vertex a s t u).val ↔ t ((a.arr s).legEquiv i) < u := by
  refine Cursor.before_vertex _ (P := fun j => t j < u) ?_ _
  intro j k hjk
  rcases hjk.eq_or_lt with rfl|hlt
  · exact le_rfl
  intro hk
  exact ((ht _).2.trans ((((a.arr s).order_pairwise _).mp h.order _ _ hlt).trans
    (ht _).1)).trans_lt hk
lemma vertex_last {t} (ht : Timed d t) {u} (hu : hi < u) :
    vertex a s t u = Fin.last _ := by
  refine Cursor.vertex_ext (A:=a.arr s) (fun i => ?_)
  rw [h.before ht,Fin.val_last]
  exact iff_of_true ((ht _).2.trans_lt ((h.end_ _).trans_lt hu)) i.isLt

lemma at_vertex {t} (ht : Timed d t) (u : ℝ) (k : ℤ) (hk : after p shutter u = k) :
    Cursor.At (a.arr s) p t u k (vertex a s t (u+k*logP p)) := by
  intro j
  simp only [h.before ht]
  exact after_slot p u k hk
    ⟨(h.lo _).trans (ht _).1,(ht _).2.trans ((h.end_ _).trans h.span)⟩

end Cut
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Sight
