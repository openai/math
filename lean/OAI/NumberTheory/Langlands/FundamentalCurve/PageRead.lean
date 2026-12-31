module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page.PageBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadTangent
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic

/-!
# Applying a tangent to a page
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {X Y : C} {H : S.Sub}
    {p : ℝ → WinRead S} {r : ∀ {X}, S.pred X → S.pred X}

theorem Tangent.map_iso (t : Tangent p H r) (f : IsoA X Y) (x : S.pred X) :
    r (S.map f.hom x) = S.map f.hom (r x) := t.obs.sp_map_iso ..

theorem Tangent.lcyl (t : Tangent p H r) (X) (x : S.pred Y) :
    r (S.ten.lcyl X x) = S.ten.lcyl X (r x) := by
  rw [TensorPP.lcyl, TensorPP.lcyl, t.map_iso, t.cyl]

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page

open Filter
open scoped Ac Topology

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {E : Ledger S}
variable {a b : E.Page} {d e : ℝ} {w u : NNReal} {X Y : C}

variable {p : ℝ → WinRead S} {r : ∀ {X}, S.pred X → S.pred X} {q : Nat.Primes}

@[instance_reducible]
def post (a : E.Page) (r : ∀ {X}, S.pred X → S.pred X) : E.Page where
  K w := r (a.K w)
  jet w _ x := r (a.jet w x)

theorem clear_post (t : WinRead.Tangent p E.H r) : (a.post r).Clear d :=
  fun _ _ => ⟨t.mem _, fun _ => t.mem _⟩

theorem den_post (t : WinRead.Tangent p E.H r) :
    r (a.den w X) = (a.post r).den w X := t.lcyl ..

theorem travels_post (t : WinRead.Tangent p E.H r)
    (h : ∀ s, a.Travels d (p s).sp q) :
    (a.post r).Travels d id q := by
  intro w u hw hu X x
  exact t.term_eq (.pre (X ◁ₐ E.rad q w u) (.var (a.jet u x))) (.var (a.jet w x))
    id (Eventually.of_forall fun s => h s hw hu x)

theorem Holds.post (h : a.Holds d) (t : WinRead.Tangent p E.H r)
    (g : ∀ s, a.Renders d (p s).sp) :
    (a.post r).Holds d where
  toOK := h.toOK
  nonneg := h.nonneg
  rk_K hw := (t.rank _).trans (h.rk_K hw)
  bot hw X := (congrArg r (h.bot hw X)).trans (den_post t)
  rank hw _ x := by rw [← den_post t, t.rank, ← h.rank hw]; exact t.rank _
  inc hw _ _ f _ _ hxy := t.inc _ (h.inc hw f hxy)
  lcyl hw Y _ x := by
    simp only [Page.post]
    rw [← t.map_iso, h.lcyl hw, t.lcyl]
  carry hw hu _ hp _ x := t.inc _ (h.carry hw hu hp x)
  sections_le hw _ x := (t.fixed (h.sections_mem _ x)).ge.trans
    (t.obs.mono (h.sections_le hw x))
  generated := by
    intro w hw X x k hx hk
    simp only [id_eq]
    rw [← den_post t, ← t.fixed (h.sections_mem w x)]
    exact t.term_eq (.var (a.jet w x)) (.sup (.var (E.sections w x)) (.var (a.den w X)))
      id (Eventually.of_forall fun s => g s hw hx hk)

variable {v : WinRead S}

theorem Clear.den_mem (c : a.Clear d) (hw : d ≤ w) (X) :
    E.H.mem (a.den w X) := E.H.lcyl X (c hw).1

theorem Clear.renders (c : a.Clear d) (h : a.Holds d) (l : v.Lights E.H) :
    a.Renders d v.sp := by
  intro w hw X x k hx hk
  rw [h.generated_eq hw hx hk]
  exact l.sp_sup (h.sections_mem w x) (c.den_mem hw X)

theorem Clear.travels (c : a.Clear d) (t : a.Travels d id q) (l : v.Lights E.H) :
    a.Travels d v.sp q := by
  intro w u hw hu X x
  have e := l.sp_pre (X ◁ₐ E.rad q w u) ((c (hw.trans hu)).2 x)
  exact e.symm.trans (congrArg v.sp (t hw hu x))

theorem cross {s} (g : v.Good s)
    (ha : a.Holds d) (hb : b.Holds e)
    (ra : a.Renders d v.sp) (rb : b.Renders e v.sp)
    (ta : a.Travels d v.sp q) (tb : b.Travels e v.sp q)
    (k : ∃ᶠ u in atTop, v.sp (a.K u) ≤ v.sp (b.K u))
    (hd : d ≤ w) (he : e ≤ w) (x : S.pred X) :
    v.sp (b.jet w x) = v.sp (a.jet w x) ⊔ v.sp (b.den w X) := by
  refine cross_den g.obs g.obs ha hb ra rb ta tb (fun _ _ => rfl)
    (k.mono ?_) hd he x
  intro u h
  have e (a : E.Page) : g.obs.sp (a.den u X) = v.ten.lcyl X (v.sp (a.K u)) := by
    rw [den, TensorPP.lcyl, TensorPP.lcyl, ← g.sp_cyl]
    exact g.obs.sp_map_iso ..
  rw [e,e]
  exact v.ten.lcyl_mono X h

end OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page
