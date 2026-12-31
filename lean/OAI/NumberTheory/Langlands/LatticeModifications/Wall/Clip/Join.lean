module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Stage

/-!
Monotonicity and disjoint union for cuts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R}
  {X Y : Space R.k} {G : GD X} {H : GD Y}
  {Z : Space (WittVector R.p R.k)}
  {T : Trait S} {j : S.Panel}
  {t : Parameter G} {u : EStamp G}
  {s : Parameter H}
  {B B' : R.Alg}

variable {x : X B} {a : B} {z : WittVector R.p B} {r : B}
  {d : EStamp G} {i n : ℕ}
  {w : Through T j t u Z} {I : QIdeal Z}

variable {v : EStamp G} {z' : Through T j t v Z} {e : EStamp G}

lemma Cut.mono [ChartedAPI R.k] (c : Cut w I d) (c' : Cut z' I e)
    (h : Hall t) (b : Cap t u n)
    (le : u.ideal ≤ v.ideal) (eq : w.Agrees z') :
    d.ideal ≤ e.ideal := by
  apply h.le_ideal
  intro B _ x hx
  obtain ⟨r,er⟩ := Equation.exists_local e x
  have := hx.perfect
  rw [er, ← c.passes_iff b hx.reg]
  have h := (c'.passes_iff (b.mono le) hx.reg).mpr er.le
  refine ⟨(le x).trans h.1, ?_⟩
  intro _ _ p
  rw [eq p { p with divides := h.1 }]
  apply h.2

private lemma split [IsLocalRing B] (x : X B) (h : Disjoint u.supp v.supp) :
    u.ideal.val x = ⊤ ∨ v.ideal.val x = ⊤ := by
  by_contra! h'
  let p : PrimeSpectrum B := ⟨IsLocalRing.maximalIdeal B, inferInstance⟩
  have hu : point x p ∈ u.supp :=
    fun e => e (IsLocalRing.le_maximalIdeal h'.1)
  have hv : point x p ∈ v.supp :=
    fun e => e (IsLocalRing.le_maximalIdeal h'.2)
  exact Set.disjoint_left.mp h hu hv

lemma Cut.union (c : Cut w I d) (c' : Cut z' I e)
    (m : Through T j t (u.mul v) Z) (w1 : m.Agrees w) (w2 : m.Agrees z')
    (h : Disjoint u.supp v.supp) :
    Cut m I (d.mul e) where
  le := by
    rw [EStamp.mul_ideal, EStamp.mul_ideal]
    intro _ _
    exact Ideal.mul_mono (c.le _) (c'.le _)
  image {B _} _ {x _ _ _} p reg ea := by
    have he := p.divides
    rw [EStamp.mul_ideal] at he ea
    change u.ideal.val x * v.ideal.val x ≤ _ at he
    change d.ideal.val x * e.ideal.val x = _ at ea
    rcases split x h with hu | hv
    · have hd : d.ideal.val x = ⊤ := top_unique (hu.ge.trans (c.le x))
      rw [hu, Ideal.top_mul] at he
      rw [hd, Ideal.top_mul] at ea
      rw [w2 p { p with divides := he }]
      exact c'.image _ reg ea
    · have hg : e.ideal.val x = ⊤ := top_unique (hv.ge.trans (c'.le x))
      rw [hv, Ideal.mul_top] at he
      rw [hg, Ideal.mul_top] at ea
      rw [w1 p { p with divides := he }]
      exact c.image _ reg ea

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip
