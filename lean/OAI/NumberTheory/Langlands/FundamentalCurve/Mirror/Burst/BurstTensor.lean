module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Burst.BurstBasic
public import OAI.CategoryTheory.Langlands.TensorAll
public import OAI.CategoryTheory.Langlands.BiexactTensor
import OAI.CategoryTheory.Langlands.AllBasic
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Assembling Bursts through slots

A lift can be extended into a larger target burst through an
intertwining (`Lifts.along`). Lifts combine under sums. In a slot
tensor product, if all bursts are idle except in one slot,
reliability of that slot suffices, and a lift there suffices when
the other incidence reads are split.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Burst

open CategoryTheory.Langlands

open scoped Ac

variable {τ : Type*} {C : Ac} {n d : ℕ}

def idle {X : C} : Burst τ X n := ⟨fun _ _ => aid X⟩

lemma map_idle {D : Ac} {X : C} (f : AF C D) :
    (idle : Burst τ X n).map f = idle := Burst.ext (by simp [map, idle])

lemma Lifts.along {X Y Z X' : C} {p : Burst τ X d} {b : Burst τ Y n}
    {i : Mor Z X} {r : Mor Z Y}
    (h : p.Lifts b i r) (f : Mor X X') {p' : Burst τ X' d}
    (hf : ∀ j t, p.pulse j t ≫ₐ f = f ≫ₐ p'.pulse j t) :
    p'.Lifts b (i ≫ₐ f) r := by
  intro j
  obtain ⟨a, w, hw⟩ := h j
  refine ⟨fun k => a k ≫ₐ f, w, fun t => ⟨(hw t).1, ?_⟩⟩
  rw [← Mor.seq_assoc, (hw t).2, Mor.sum_seq]
  simp only [Mor.seq_assoc, hf]

variable {I : Type*} [Finite I] {X Y Z : I → C}

lemma lifts_sum {A : C} {p : Burst τ A d} {b : ∀ k, Burst τ (Y k) n}
    {i : ∀ k, Mor (Z k) A} {r : ∀ k, Mor (Z k) (Y k)}
    (h : ∀ k, p.Lifts (b k) (i k) (r k)) :
    p.Lifts (.sum b) (bipro.desc i) (bipro.map r) := by
  intro j
  choose a w hw using fun k => h k j
  refine ⟨fun l => bipro.desc fun k => a k l,
    fun t => bipro.map fun k => w k t, fun t => ⟨?_, ?_⟩⟩
  · refine bipro.ext_out fun k => ?_
    rw [bipro.incl_map_seq, bipro.incl_map, ← Mor.seq_assoc, (hw k t).1]
    exact (bipro.incl_map (fun k => (b k).pulse j t) k).symm
  · refine bipro.ext_out fun k => ?_
    rw [bipro.incl_map_seq, bipro.incl_desc, (hw k t).2, Mor.seq_sum]
    simp

variable [Tensor C]

def tensor {A B : C} (a : Burst τ A n) (b : Burst τ B n) :
    Burst τ (A ⊗ₒ B) n :=
  ⟨fun i t => a.pulse i t ⊗ₐ b.pulse i t⟩

def all (a : ∀ k, Burst τ (X k) n) : Burst τ (tAll X) n :=
  ⟨fun i t => tAllMap fun k => (a k).pulse i t⟩

lemma idle_tensor_idle {A B : C} :
    (.tensor idle idle : Burst τ (A ⊗ₒ B) n) = idle :=
  Burst.ext (by simp [tensor, idle])

lemma reliable_all [Abel C] [TensorExact C]
    {a : ∀ k, Burst τ (X k) n} (k : I)
    (ha : (a k).Reliable) (hid : ∀ j, j ≠ k → a j = idle) :
    (all a).Reliable := by
  let b := (a k).map (tRight (tAll fun j : {j // j ≠ k} => X j))
  have eq : all a = b.pull (tAllPeel X k) := by
    apply Burst.ext
    funext i t
    change tAllMap (fun j => (a j).pulse i t) = _
    rw [← (tAllPeel X k).hom_isIso.cancel_right, tAllPeel_nat]
    simp [show ∀ j : {j // j ≠ k}, a j = idle from fun j => hid _ j.2, idle, pull, b, map]
    rfl
  exact eq ▸ (ha.map (tRight_exact _)).pull _

/-- Sum rule when only one slot varies. -/
private lemma focal_sum (k : I) (u : ∀ j, Mor (X j) (Y j))
    (v : Fin d → ∀ j, Mor (X j) (Y j))
    (h : u k = ∑ i, v i k)
    (e : ∀ i j, j ≠ k → v i j = u j) :
    tAllMap u = ∑ i, tAllMap (v i) := by
  rw [← (tAllPeel Y k).hom_isIso.cancel_right, tAllPeel_nat,
    h, sum_tMap, Mor.seq_sum, Mor.sum_seq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tAllPeel_nat]
  exact congrArg _ (congrArg _ (congrArg _ (funext fun j => (e i _ j.2).symm)))

lemma lifts_all {p : ∀ j, Burst τ (X j) d} {b : ∀ j, Burst τ (Y j) n}
    {i : ∀ j, Mor (Z j) (X j)} {r : ∀ j, Mor (Z j) (Y j)}
    (k : I) (h : (p k).Lifts (b k) (i k) (r k))
    (hid : ∀ j, j ≠ k → p j = idle ∧ b j = idle ∧ ∃ s, s ≫ₐ r j = aid _) :
    (all p).Lifts (all b) (tAllMap i) (tAllMap r) := by
  intro l
  have slot (j) : ∃ (w : τ → Mor (Y j) (Z j)) (a : Fin d → Mor (Y j) (X j)),
      ∀ t, w t ≫ₐ r j = (b j).pulse l t ∧
        (j = k → w t ≫ₐ i j = ∑ m, a m ≫ₐ (p j).pulse m t) ∧
        (j ≠ k → ∀ m, a m ≫ₐ (p j).pulse m t = w t ≫ₐ i j) := by
    by_cases hj : j = k
    · subst j
      obtain ⟨a, w, hw⟩ := h l
      exact ⟨w, a, fun t => ⟨(hw t).1, fun _ => (hw t).2, fun hk => absurd rfl hk⟩⟩
    · obtain ⟨hp, hb, s, hs⟩ := hid j hj
      rw [hp, hb]
      exact ⟨fun _ => s, fun _ => s ≫ₐ i j, fun _ => ⟨hs, fun hk => absurd hk hj,
        fun _ _ => Mor.seq_aid _⟩⟩
  choose w a hw using slot
  refine ⟨fun m => tAllMap fun j => a j m, fun t => tAllMap fun j => w j t, fun t => ⟨?_, ?_⟩⟩
  · rw [← tAllMap_seq]
    exact congrArg tAllMap (funext fun j => (hw j t).1)
  · simp only [all, ← tAllMap_seq]
    exact focal_sum k _ _ ((hw k t).2.1 rfl) (fun m j hj => (hw j t).2.2 hj m)

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Burst
