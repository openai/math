module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelCore
public import OAI.NumberTheory.Transcendence.Modularity.LLC.EDomAW

/-! # Compatible markings of one fixed EC

Given compatible points at all safe levels of fixed depth, realized
by markings, one can realize them on a single curve with compatible
markings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing

/-- Compatible family of markings of a fixed curve. -/
structure Markings (q : Nat.Primes) (d : ℕ) (k : Type) [Field k] where
  E : EC k
  mark (m : DLvl q d) : Vec m.lvl →+ E.Pt
  compat {m n : DLvl q d} (h : m ≤ n) (v) : mark n (Vec.inc h v) = mark m v
  modeled (m : DLvl q d) : ∃ x, Models (m := m.lvl) x ⟨E, mark m⟩

namespace Markings
variable {q : Nat.Primes} {d : ℕ} {k : Type} [Field k] {l m n : DLvl q d}

abbrev atLevel (A : Markings q d k) (m : DLvl q d) : Mark m.lvl k :=
  ⟨A.E, A.mark m⟩

lemma restrict (A : Markings q d k) (h : m ≤ n) :
    (A.atLevel n).restrict h = A.atLevel m :=
  Mark.ext rfl (fun v => congrArg EC.Pt.val (A.compat h v))

private lemma lift_unique
    {x : (X m).pt k} {y : (X n).pt k} {α : Mark m.lvl k} {β : Mark n.lvl k}
    (hx : Models x α) (hy : Models y β) (h : m ≤ n)
    (hxy : (fallback h).pt y = x) :
    ∃! f : Vec n.lvl →+ α.E.Pt, Models y ⟨α.E, f⟩ ∧
      ∀ v, f (Vec.inc h v) = α.mark v := by
  have hβ := hy.restrict h hx.good
  rw [hxy] at hβ
  let e := hβ.toIso hx
  refine ⟨(β.transport e.iso).mark, ⟨hy.transport e.iso, e.pt_mark⟩, ?_⟩
  rintro f ⟨hf,hfα⟩
  let b := hy.toIso hf
  let b' : (β.restrict h).Iso α :=
    ⟨b.iso, fun v => (b.pt_mark _).trans (hfα v)⟩
  have he : e = b' := (hβ.subsingleton_iso _).allEq ..
  rw [he]
  exact AddMonoidHom.ext fun v => (b.pt_mark v).symm

theorem exists_realizing (x : ∀ m : DLvl q d, (X m).pt k)
    (hx : ∀ m, ∃ α, Models (x m) α)
    (compat : ∀ {m n : DLvl q d} (h : m ≤ n), (fallback h).pt (x n) = x m) :
    ∃ A : Markings q d k, ∀ m, Models (x m) (A.atLevel m) := by
  let l : DLvl q d := default
  choose α hα using hx
  choose f hf uf using fun n h =>
    lift_unique (hα l) (hα n) h (compat h)
  have fg {m n : DLvl q d} (lm : l ≤ m) (mn : m ≤ n) (v : Vec m.lvl) :
      f n (lm.trans mn) (Vec.inc mn v) = f m lm v := by
    apply DFunLike.congr_fun (uf m lm ((f n (lm.trans mn)).comp (Vec.inc mn)) ?_) v
    constructor
    · have := (hf n (lm.trans mn)).1.restrict mn (hα m).good
      rw [compat mn] at this
      exact this
    · intro w
      rw [AddMonoidHom.comp_apply, Vec.inc_inc]
      exact (hf _ _).2 _
  let g (m : DLvl q d) : Vec m.lvl →+ (α l).E.Pt :=
    (f (l ⊔ m) le_sup_left).comp (Vec.inc (show m ≤ l ⊔ m from le_sup_right))
  have hg (m) : Models (x m) ⟨_,g m⟩ := by
    have h : m ≤ l ⊔ m := le_sup_right
    have := (hf (l ⊔ m) le_sup_left).1.restrict h (hα m).good
    rw [compat h] at this
    exact this
  refine ⟨⟨_,g,?_,fun m => ⟨_,hg m⟩⟩, hg⟩
  intro m n mn v
  dsimp only [g, AddMonoidHom.comp_apply]
  rw [← fg le_sup_left (sup_le_sup_left mn l), Vec.inc_inc, Vec.inc_inc]

end Markings

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing
