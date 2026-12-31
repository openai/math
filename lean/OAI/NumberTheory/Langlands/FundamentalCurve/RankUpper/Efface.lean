module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper.Graded
import OAI.NumberTheory.Langlands.SbFactor

/-! # Effacement moves -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper

open scoped Ac
open bip

variable {C : Ac} [Abel C] {A B D X Y Z : C}

private theorem kill {i : Mor A B} {p : Mor B D} (h : ShortExactA i p) (a) : p (i a) = 0 :=
  (h.exact _).mpr ⟨_,rfl⟩

private theorem descends {i : Mor A B} {p : Mor B D} (h : ShortExactA i p)
    (f : Mor B X) (hf : ∀ a, f (i a) = 0) : ∃ d : Mor D X, ∀ b, d (p b) = f b := by
  have hk : p.ker ≤ f.ker := by
    intro b hb
    obtain ⟨a,rfl⟩ := (h.exact _).mp hb
    exact hf a
  obtain ⟨d,e⟩ := h.epic.exists_desc f hk
  exact ⟨d, fun b => by rw [← Mor.seq_apply, e]⟩

private theorem cokernel_pair {f : Mor A X} {g : Mor X Y} {p : Mor X B} {q : Mor Y D} {r : Mor Y Z}
    (u : ShortExactA f p) (v : ShortExactA g q) (w : ShortExactA (f ≫ₐ g) r) :
    Slice B Z D := by
  obtain ⟨i,h⟩ := descends u (g ≫ₐ r) (fun a => by simpa using kill w a)
  simp only [Mor.seq_apply] at h
  obtain ⟨j,k⟩ := descends w q (fun _ => by rw [Mor.seq_apply, kill v])
  refine ⟨i,j, Mor.monic_iff.mpr ?_, ?_, ?_⟩
  · intro b
    obtain ⟨x,rfl⟩ := u.epic b
    rw [h, w.exact]
    rintro ⟨a,e⟩
    rw [Mor.seq_apply] at e
    rw [← v.monic e, kill u]
  · intro z
    constructor
    · obtain ⟨y,rfl⟩ := w.epic z
      rw [k, v.exact]
      rintro ⟨x,rfl⟩
      exact ⟨_, h _⟩
    · rintro ⟨b,rfl⟩
      obtain ⟨x,rfl⟩ := u.epic b
      rw [h,k, kill v]
  · intro d
    obtain ⟨y,rfl⟩ := v.epic d
    exact ⟨_,k _⟩

private theorem efface {i : Mor A B} {p : Mor B D} {f : Mor A Y} {r : Mor Y Z}
    (u : ShortExactA i p) (v : ShortExactA f r) (l : Mor B Y) (e : i ≫ₐ l = f) :
    Slice B (bip D Y) Z := by
  replace e (a) : l (i a) = f a := by rw [← Mor.seq_apply,e]
  obtain ⟨j,h⟩ := descends u (l ≫ₐ r) (fun a => by rw [Mor.seq_apply,e,kill v])
  simp only [Mor.seq_apply] at h
  refine ⟨lift p l, desc (-j) r, Mor.monic_iff.mpr ?_, ?_, ?_⟩
  · intro b
    simp
    intro s t
    obtain ⟨a,rfl⟩ := (u.exact _).mp s
    rw [e] at t
    rw [Mor.monic_iff.mp v.monic a t, Mor.map_zero]
  · intro z
    constructor
    · intro s
      obtain ⟨b,hb⟩ := u.epic (fst.act z)
      have : r (snd.act z - l b) = 0 := by
        rw [Mor.map_sub, ← h, hb, sub_eq_add_neg, add_comm]
        simpa using s
      obtain ⟨a,ha⟩ := (v.exact _).mp this
      refine ⟨i a + b, ?_⟩
      apply el_ext
      · simp [kill u,hb]
      · simp [e,ha]
    · rintro ⟨b,rfl⟩; simp [h]
  · intro z
    obtain ⟨y,rfl⟩ := v.epic z
    exact ⟨pair 0 y, by simp⟩

/-- The reverse move, from effacement of one short exact sequence by a
composite of two admissible monomorphisms. -/
theorem graded_efface {Z' : C} {i : Mor A B} {p : Mor B D} {f : Mor A X} {g : Mor X Y}
    {q : Mor X Z} {r : Mor Y Z'}
    (u : ShortExactA i p) (v : ShortExactA f q) (w : ShortExactA g r)
    (h : ∃ l, i ≫ₐ l = f ≫ₐ g)
    {s t} (b : Graded B s) (z : Graded Z' t) :
    Graded (bip D Y) (t ++ Z :: s) := by
  obtain ⟨l,e⟩ := h
  have a : ShortExactA (f ≫ₐ g) (f ≫ₐ g).range.proj :=
    ⟨v.monic.seq w.monic, Mor.exact_range _, Sb.proj_epic _⟩
  simpa using Graded.append (efface u a l e)
    (Graded.append (cokernel_pair v w a) z (.one _)) b

end OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper
