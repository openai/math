module

public import OAI.NumberTheory.Langlands.HorizontalCategory
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Displayed actions

Helper for recognizing an endomorphism through its action along a
coordinate chart: the chart consists of a fixed restriction and a
subobject varying horizontally. This includes a criterion for
horizontal coherence across widths.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open scoped Ac

variable {D : Ac} [Abel D] {X Y X' Y' : D}

/-- The two actions intertwine on s along r. -/
def Displays (s : Sb X) (r : Mor X Y) (u : Mor X X) (v : Mor Y Y) : Prop :=
  ∀ x ∈ s, v (r x) = r (u x)

namespace Displays

variable {s : Sb X} {r : Mor X Y} {u : Mor X X} {v : Mor Y Y}

theorem mono {t} (h : Displays s r u v) (h' : t ≤ s) : Displays t r u v :=
  fun _ hx => h _ (h' hx)

theorem aid (s : Sb X) (r : Mor X Y) : Displays s r (aid X) (aid Y) := by
  intro x _
  simp

theorem zero (s : Sb X) (r : Mor X Y) : Displays s r 0 0 := by
  intro x _
  simp

theorem add {u' v'} (h : Displays s r u v) (h' : Displays s r u' v') :
    Displays s r (u + u') (v + v') := by
  intro x hx
  simp [h x hx, h' x hx]

theorem seq {u' v'} (h : Displays s r u v) (h' : Displays s r u' v')
    (hu : u.push s ≤ s) :
    Displays s r (u ≫ₐ u') (v ≫ₐ v') := by
  intro x hx
  have hx' : u x ∈ s := hu ⟨x,hx,rfl⟩
  simp [h x hx, h' _ hx']

theorem iff_incl :
    Displays s r u v ↔ s.incl ≫ₐ r ≫ₐ v = s.incl ≫ₐ u ≫ₐ r := by
  refine ⟨fun h => Mor.ext fun x => by simp [h _ (s.incl_mem x)], ?_⟩
  intro h x hx
  obtain ⟨z,rfl⟩ := Sb.mem_iff.mp hx
  simpa using congrArg (fun f : Mor s.obj Y => f z) h

theorem push (h : Displays s r u v) :
    v.push (r.push s) = r.push (u.push s) := by
  simpa only [Mor.range_seq, Mor.seq_push, Sb.range_incl] using
    congrArg Mor.range (iff_incl.mp h)

theorem exists_display (u : Mor X X) (hm : (s.incl ≫ₐ r).Monic) (he : r.push s = ⊤) :
    ∃ v, Displays s r u v := by
  have he' : (s.incl ≫ₐ r).Epic := Mor.epic_iff_range.mpr (by
    rw [Mor.range_seq, Sb.range_incl, he])
  obtain ⟨g,hg,-⟩ := Mor.isIso_iff.mpr ⟨hm,he'⟩
  refine ⟨g ≫ₐ s.incl ≫ₐ u ≫ₐ r, iff_incl.mpr ?_⟩
  rw [← Mor.seq_assoc, ← Mor.seq_assoc, hg, Mor.aid_seq]

private theorem covers (he : r.push s = ⊤) (y : El Y) : ∃ x ∈ s, r x = y := by
  apply Mor.mem_push.mp
  rw [he]
  trivial

theorem unique {v'} (h : Displays s r u v) (h' : Displays s r u v')
    (he : r.push s = ⊤) : v = v' := by
  refine Mor.ext fun y => ?_
  obtain ⟨x,hx,rfl⟩ := covers he y
  rw [h x hx, h' x hx]

theorem transfer {t : Sb X'} {q : Mor X' Y} {u' : Mor X' X'}
    (d : Mor X X') (hs : d.push s = t)
    (hr : d ≫ₐ q = r) (hu : u ≫ₐ d = d ≫ₐ u') :
    Displays s r u v ↔ Displays t q u' v := by
  subst t r
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    have z := h x hx
    rw [Mor.seq_apply, Mor.seq_apply, ← Mor.seq_apply u, hu, Mor.seq_apply] at z
    exact z
  · intro h x hx
    rw [Mor.seq_apply, Mor.seq_apply, ← Mor.seq_apply u, hu, Mor.seq_apply]
    exact h _ ⟨x,hx,rfl⟩

theorem intertwine {t : Sb X'} {q : Mor X' Y'} {u' : Mor X' X'} {v' : Mor Y' Y'}
    (h : Displays s r u v) (h' : Displays t q u' v') (he : r.push s = ⊤)
    (d : Mor X X') (a : Mor Y Y')
    (hs : d.push s ≤ t) (hr : r ≫ₐ a = d ≫ₐ q) (hu : u ≫ₐ d = d ≫ₐ u') :
    v ≫ₐ a = a ≫ₐ v' := by
  refine Mor.ext fun y => ?_
  obtain ⟨x,hx,rfl⟩ := covers he y
  rw [Mor.seq_apply, h x hx, ← Mor.seq_apply, Mor.seq_apply a, ← Mor.seq_apply r a x,
    hr, Mor.seq_apply, Mor.seq_apply, h' _ (hs ⟨x,hx,rfl⟩), ← Mor.seq_apply u, hu, Mor.seq_apply]

section

open Arrows Arrows.Scene.Windows bip

variable {C : Ac.{0}} {S : Scene C} (W : S.Windows) {A B : C}
variable (R : Mor (W.inc A) (W.inc B)) (U : Mor (W.inc A) (W.inc A))

private def chart : Mor (W.inc A) (W.inc (bip B B)) :=
  (R ≫ₐ W.inc.map inl) + (U ≫ₐ R ≫ₐ W.inc.map inr)

private theorem graph {a : ℝ} {s : Sb (W.dual a A)}
    {v : Mor (W.dual a B) (W.dual a B)}
    (hv : Displays s ((W.eval a).map R) ((W.eval a).map U) v)
    (he : ((W.eval a).map R).push s = ⊤) :
    (W.dual a).graphSb v = ((W.eval a).map (chart W R U)).push s := by
  have f (x) (hx : x ∈ s) :
      (W.eval a).map (chart W R U) x =
        (W.dual a).pair ((W.eval a).map R x) (v ((W.eval a).map R x)) := by
    rw [hv x hx]
    simp [chart, AF.pair]
  ext z
  rw [← (W.dual a).pair_eta z]
  generalize ((W.dual a).map fst).act z = y
  generalize ((W.dual a).map snd).act z = y'
  rw [AF.pair_mem_graphSb]
  constructor
  · rintro rfl
    obtain ⟨x,hx,rfl⟩ := covers he y
    exact ⟨x,hx,f x hx⟩
  · rintro ⟨x,hx,h⟩
    rw [f x hx, AF.pair_inj] at h
    rw [← h.1, h.2]

/-- Cross-height graph compatibility follows if the actions are
displayed on compatible subobjects via common horizontal arrows. -/
theorem cross {a b t : ℝ} (st : Step a b t) {s : Sb (W.dual a A)} {s' : Sb (W.dual b A)}
    {v : Mor (W.dual a B) (W.dual a B)} {v' : Mor (W.dual b B) (W.dual b B)}
    (hv : Displays s ((W.eval a).map R) ((W.eval a).map U) v)
    (hv' : Displays s' ((W.eval b).map R) ((W.eval b).map U) v')
    (he : ((W.eval a).map R).push s = ⊤)
    (he' : ((W.eval b).map R).push s' = ⊤)
    (hs : W.Cross a b t s s') :
    W.Cross a b t ((W.dual a).graphSb v) ((W.dual b).graphSb v') := by
  rw [graph W R U hv he, graph W R U hv' he']
  exact hs.push st _

end

end Displays

end OAI.NumberTheory.Langlands.WeightMonodromy
