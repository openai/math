module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Ready
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.WinTranslate

/-!
# Transporting arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith
open Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
  {r : Base.Relay U A B} {n : I → ℕ}

/-- Compatibility with slides (isolated for import locality). -/
def Slides (r : Base.Relay U A B) : Prop :=
  ∀ {X Z} (q : Bridge r.p X Z) p {a b c d}, a ≤ c → b ≤ d → ∀ x,
    ((B.prime p).slide a b c d _).push ((r.prime p).win q a b x) =
      (r.prime p).win q c d (fun i => (((A i).prime p).slide a b c d _).push (x i))

namespace Rail

structure Admits (U : UFrame I) (R T : Rail A n) (f : R.Arrow T) : Prop where
  left : R.Active U
  right : T.Active U
  often : ∀ᶠ i in U.f, (R.s i).Filtered (T.s i) (f i)

variable {R T S : Rail A n} {f : R.Arrow T} {g : T.Arrow S}

theorem Admits.seq (h : R.Admits U T f) (k : T.Admits U S g) :
    R.Admits U S (fun i => f i ≫ₐ g i) :=
  ⟨h.left, k.right, (h.often.and k.often).mono fun _ a => a.1.seq a.2⟩

theorem Admits.map_seq (h : R.Admits U T f) (k : T.Admits U S g) :
    ∀ᶠ i in U.f, R.map S (fun i => f i ≫ₐ g i) i = R.map T f i ≫ₐ T.map S g i :=
  (h.often.and k.often).mono fun _ a => a.1.map_seq a.2

theorem map_id (R : Rail A n) : R.map R (fun _ => aid _) = fun _ => aid _ :=
  funext fun i => (R.s i).map_id

end Rail

namespace Rack

variable {R T S : Rail A n} (m : Rack r R) (k : Rack r T) (l : Rack r S)
  {f : R.Arrow T} {g : T.Arrow S}

theorem lift_id (hr : R.Active U) : m.lift m (fun _ => aid _) = aid _ := by
  rw [m.lift_eq m hr hr, R.map_id, Bridge.mor_aid]

theorem push_id (hr : R.Active U) : m.push m (fun _ => aid _) = id := by
  rw [m.push_eq m hr hr, R.map_id, Panel.push_id]

theorem slide [GoodModelAPI] (hs : Slides r) (hr : R.Active U)
    (p) {a b c d} (ha : a ≤ c) (hb : b ≤ d) (x) :
    ((B.prime p).slide a b c d _).push (m.wet p a b x) ≤
      m.wet p c d (fun i => (((A i).prime p).slide a b c d _).push (x i)) := by
  rw [m.wet_eq hr, m.wet_eq hr, hs (m.q hr) p ha hb]
  exact (r.prime p).win_mono _ (.of_forall fun i => (R.s i).slide ..)

theorem translate [GoodModelAPI] (hr : R.Active U)
    (p) {a b c d} (e : Arith.width a b = Arith.width c d) (x) :
    (B.prime p).translate e _ (m.wet p a b x) =
      m.wet p c d (fun i => ((A i).prime p).translate e _ (x i)) := by
  rw [m.wet_eq hr, m.wet_eq hr, ← PlaceBridge.win_translate]
  exact congrArg _ (funext fun i => (R.s i).translate ..)

variable (h : R.Admits U T f)

include h

theorem lift_congr {f'} (he : ∀ᶠ i in U.f, f i = f' i) :
    m.lift k f = m.lift k f' := by
  rw [m.lift_eq k h.left h.right, m.lift_eq k h.left h.right]
  exact Bridge.mor_congr _ _ (he.mono fun i => congrArg ((R.s i).map (T.s i)))

theorem push_congr {f'} (he : ∀ᶠ i in U.f, f i = f' i) :
    m.push k f = m.push k f' := by
  rw [m.push_eq k h.left h.right, m.push_eq k h.left h.right]
  exact Panel.push_congr _ _ _ _ (he.mono fun i => congrArg ((R.s i).map (T.s i)))

theorem lift_seq (hg : T.Admits U S g) :
    m.lift l (fun i => f i ≫ₐ g i) = m.lift k f ≫ₐ k.lift l g := by
  rw [m.lift_eq l h.left hg.right, m.lift_eq k h.left h.right, k.lift_eq l hg.left hg.right,
    ← Bridge.mor_seq]
  exact Bridge.mor_congr _ _ (h.map_seq hg)

theorem push_seq (hg : T.Admits U S g) :
    m.push l (fun i => f i ≫ₐ g i) = k.push l g ∘ m.push k f := by
  rw [m.push_eq l h.left hg.right, m.push_eq k h.left h.right, k.push_eq l hg.left hg.right,
    ← Panel.push_seq]
  exact Panel.push_congr _ _ _ _ (h.map_seq hg)

theorem push_gap (x y) : gap (m.push k f x) (m.push k f y) ≤ gap x y := by
  rw [m.push_eq k h.left h.right]
  exact Panel.push_gap ..

theorem push_sup (x y) : m.push k f (x ⊔ y) = m.push k f x ⊔ m.push k f y := by
  rw [m.push_eq k h.left h.right]
  exact Panel.push_sup ..

theorem push_visible (x) (hx : m.span.Visible x) :
    k.span.Visible (m.push k f x) ∧
      k.span.send (m.push k f x) = (m.liftG k f).push (m.span.send x) := by
  rw [liftG, m.lift_eq k h.left h.right, m.push_eq k h.left h.right]
  exact (m.panel h.left).push_visible (k.panel h.right) (R.map T f) x hx

theorem push_dry (x) :
    m.push k f (m.dry x) ≤ k.dry (Panel.direct f x) := by
  rw [m.push_eq k h.left h.right, m.dry_eq h.left, k.dry_eq h.right]
  refine le_trans (Panel.push_lim (m.panel h.left) (k.panel h.right) _ _).le ?_
  exact (k.lim h.right).mono (h.often.mono fun i hi => hi.push_dry (x i))

theorem push_wet [GoodModelAPI] (p a b x) :
    (((B.prime p).reduce a b).map (m.lift k f)).push (m.wet p a b x) ≤
      k.wet p a b (fun i => ((((A i).prime p).reduce a b).map (f i)).push (x i)) := by
  rw [m.lift_eq k h.left h.right, m.wet_eq h.left, k.wet_eq h.right,
    ← (r.prime p).mor_reduce, ← PlaceBridge.win_push]
  exact (r.prime p).win_mono _ (h.often.mono fun i hi => hi.push_wet _ _ _ (x i))

end Rack

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
