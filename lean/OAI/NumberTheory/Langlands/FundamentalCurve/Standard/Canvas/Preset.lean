module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Faces
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Seeds

/-!
# A token controlled by unary operators of the wider models
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open Shadow
open scoped Classical

variable {k : Type} [Field k] {C : Canvas k}

namespace Wide

variable (W : C.Wide)

/-- At one pose, the token tests detect an operator in the wider model:
a test commuting on single overlaps with the token seeds in the stage's model
commutes with this operator after widening. Allow any placement. -/
def Detects (i : C.pool.I) (a : Pose C.E)
    (seed : C.pool.I → Finset C.pool.I → (C.X.scope.model a).R → Prop)
    (x : (W.model a).R) : Prop :=
  ∀ (p : C.pool.Move) (t y), y ∈ (C.X.scope.model a).onWord t →
    (∀ s z, seed (p i) s z → OnlyAt (p i) s t → Commute z y) →
    Commute ((W.model a).move p x) (W.enlarge.map a y)

variable {W}

theorem Detects.move {i a seed x} (h : W.Detects i a seed x) (q : C.pool.Move) :
    W.Detects (q i) a seed ((W.model a).move q x) := by
  intro p t y m c
  rw [← Model.move_mul]
  exact h _ t y m c

end Wide

variable (C)

/-- Unary controls: a commuting family of rational generic operators on a single wire. -/
structure Preset (i : C.pool.I) where
  controls : Set C.d.R
  rat {x} : x ∈ controls → C.D.sc.rat x
  word {x} : x ∈ controls → x ∈ C.d.onWord {i}
  joint {x y} : x ∈ controls → y ∈ controls → Commute x y

namespace Preset

variable {C} {i : C.pool.I} (P : C.Preset i) (W : C.Wide)

/-- At a fixed pose representative, consider control values available in
the wider model. No comparison between representatives needed. -/
def Front (a : Pose C.E) (r : a.Rep) (z : (W.model a).R) : Prop :=
  ∃ x ∈ P.controls, W.Reads (C.profile x) a r z

section

variable {P W} {a : Pose C.E} {r : a.Rep} {x y : (W.model a).R}

theorem Front.word (hx : P.Front W a r x) :
    x ∈ (W.model a).onWord {i} := by
  obtain ⟨_, m, h⟩ := hx
  exact h.supp fun _ => C.D.sc.tr_word _ (P.rat m) (P.word m)

theorem Front.joint (hx : P.Front W a r x) (hy : P.Front W a r y) :
    Commute x y := by
  obtain ⟨x', m, h⟩ := hx
  obtain ⟨y', n, g⟩ := hy
  have e : (fun t => C.profile x' t * C.profile y' t) =
      (fun t => C.profile y' t * C.profile x' t) := by
    funext t
    unfold profile
    rw [← C.D.sc.mul.tr _ (P.rat m) (P.rat n), (P.joint m n).eq,
      C.D.sc.mul.tr _ (P.rat n) (P.rat m)]
  exact Scope.Reads.unique (h.mul g) (e.symm ▸ g.mul h)

theorem Front.placed (hx : P.Front W a r x) (hy : P.Front W a r y)
    (p q : C.pool.Move) (h : p i = q i) :
    Commute ((W.model a).move p x) ((W.model a).move q y) := by
  have : (W.model a).move p x = (W.model a).move q x :=
    (W.model a).move_congr hx.word (by simpa using h)
  rw [this]
  exact (hx.joint hy).map _

end

/-- Use as seed generators all operators controlled by the front at
every representative. Controlled means: a placed copy commutes with
each test (in the wider model) on single overlap that commutes with
the placed front. -/
structure Seed (a : Pose C.E) (s : Finset C.pool.I) (x : (C.X.scope.model a).R) : Prop where
  row : i ∈ s
  mem : x ∈ (C.X.scope.model a).onWord s
  control (r : a.Rep) (p : C.pool.Move) {t y} :
    y ∈ (W.model a).onWord t →
    OnlyAt (p i) (s.map p.emb) t →
    (∀ z, P.Front W a r z → Commute ((W.model a).move p z) y) →
    Commute ((W.model a).move p (W.enlarge.map a x)) y

def seeds : Seeds C.X.scope.model i where
  gen := P.Seed W
  valid h := ⟨h.row, h.mem⟩
  commute {a} _ _ _ _ hx hy p q h meet := by
    apply W.enlarge.reflect
    rw [W.enlarge.move, W.enlarge.move]
    let r : a.Rep := Classical.ofNonempty
    refine hx.control r p ((W.model a).move_mem q (W.enlarge.word a hy.mem)) meet ?_
    intro z front
    refine (hy.control r q ((W.model a).move_mem p front.word) ?_ ?_).symm
    · rw [Finset.map_singleton, Place.emb_apply, h]
      exact fun _ _ m => Finset.mem_singleton.mp m
    · exact fun _ g => g.placed front q p h.symm

abbrev token := (P.seeds W).token

theorem seed {a s x} (g : P.Seed W a s x) (p : C.pool.Move) :
    (P.token W).seed (p i) a (s.map p.emb) ((C.X.scope.model a).move p x) :=
  (P.token W).move p ((P.seeds W).seed_token g)

/-- Place the token on the global palette of rows; in each stage it
has the same seeds at all poses that stage keeps. -/
theorem fresh (X : Set C.pool.I) (small : Cardinal.mk X < C.pool.κ) :
    ∃ p : C.pool.Move, p i ∉ X ∧ C.X.palette.color (p i) = P.token W := by
  obtain ⟨j, c, n⟩ := Place.exists_row C.pool.aleph0_le _
    (fun t => (C.X.palette.full t).ge) X small (P.token W)
  have w : C.pool.wire i = C.pool.wire j := by rw [← C.X.palette.wire j, c]; rfl
  obtain ⟨p, e, _⟩ := Place.exists_swap w
  exact ⟨p.val, e.symm ▸ n, e.symm ▸ c⟩

end Preset
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
