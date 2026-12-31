module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Round
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Loom broadcasts are initial
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander
open Mirror Filter
open scoped Ac Topology

variable {L : Ac.{0}} [Tensor L] {I : Type} {U : UFrame I}
  {A : I → Gear} {z : ∀ i, TFun L (A i).N}

private lemma bill (S : WireSys L) {X Y} (f : Mor X Y) (q) :
    rk (S.pre f q) = rk (⊤ : S.pred X) - rk (S.map f ⊤) + rk (S.map f ⊤ ⊓ q) := by
  have h : rk (⊤ : S.pred X) = rk (S.pre f ⊥) + rk (S.map f ⊤) := by
    simpa only [top_inf_eq] using! S.len.add f ⊤
  rw [h, add_sub_cancel_right]
  exact S.len.pre f q

private lemma emit (S T : WireSys L)
    (g : ∀ {X}, S.pred X → T.pred X)
    (rk' : ∀ {X} (x : S.pred X), rk (g x) = rk x)
    (top : ∀ {X}, g (⊤ : S.pred X) = ⊤)
    (sup : ∀ {X} (x y : S.pred X), g (x ⊔ y) = g x ⊔ g y)
    (map : ∀ {X Y} (f : Mor X Y) x, g (S.map f x) = T.map f (g x))
    (cyl : ∀ Y {X} (x : S.pred X), g (S.ten.cyl Y x) = T.ten.cyl Y (g x)) :
    ∃ e : S.Emb T, @e.app = @g := by
  have mono {X} : Monotone (g (X := X)) := by
    intro x y l
    rw [← sup_eq_right, ← sup, sup_eq_right.mpr l]
  have inf {X} (x y : S.pred X) : g (x ⊓ y) = g x ⊓ g y := by
    refine eq_of_le_of_rk_ge (le_inf (mono inf_le_left) (mono inf_le_right)) ?_
    rw [rk']
    have h := rk_sup_add_rk_inf (g x) (g y)
    rw [← sup,rk',rk',rk', ← rk_sup_add_rk_inf] at h
    exact (add_left_cancel h).le
  refine ⟨⟨⟨@g,top,?_,sup,inf,map,?_⟩,cyl,rk'⟩,rfl⟩
  · exact (eq_of_le_of_rk_ge bot_le (by rw [rk']; simp)).symm
  intro X Y f y
  refine eq_of_le_of_rk_ge ?_ ?_
  · rw [← T.map_le_iff, ← map]
    exact mono (S.map_pre_le f y)
  · rw [rk', bill S,bill T, ← top, ← map, ← inf,rk',rk',rk']

namespace Broadcast
variable {C T : Ac.{0}} [Abel C] [Measured C] [Abel T] [Measured T]
  {F : AF L C} {p : Porthole F} {G : AF L T} {q : Porthole G}
  (a : Broadcast U A z p) (b : Broadcast U A z q)

def Surj : Prop := ∀ X, Function.Surjective (a.cls (X := X))

private lemma pay {X} (x : ∀ i, (A i).c.Cut (z i X)) :
    rk (q.tag (b.cls x)) = rk (p.tag (a.cls x)) :=
  tendsto_nhds_unique (b.rank x) (a.rank x)

private lemma sub {X} (x y : ∀ i, (A i).c.Cut (z i X))
    (h : a.cls x ≤ a.cls y) : b.cls x ≤ b.cls y := by
  rw [← sup_eq_right, ← b.sup]
  symm
  let xy := fun i => x i ⊔ y i
  change q.tag (b.cls y) = q.tag (b.cls xy)
  refine eq_of_le_of_rk_ge (show b.cls y ≤ _ from b.sup x y ▸ le_sup_right) ?_
  unfold xy
  rw [a.pay b, a.pay b, a.sup,sup_eq_right.mpr h]

theorem compare (onto : a.Surj) :
    ∃ e : p.Emb q, ∀ {X} (x : ∀ i, (A i).c.Cut (z i X)), e.sb (a.cls x) = b.cls x := by
  choose up h using (show a.Surj from onto)
  let g : ∀ {X}, Sb (F X) → Sb (G X) := fun x => b.cls (up _ x)
  have gx {X} (x : ∀ i, (A i).c.Cut (z i X)) : g (a.cls x) = b.cls x :=
    le_antisymm (a.sub b _ _ (h ..).le) (a.sub b _ _ (h ..).ge)
  suffices ∃ e : p.Emb q, @e.app = @g by
    obtain ⟨e,d⟩ := this
    refine ⟨e,fun {X} x => ?_⟩
    change e.app _ = _
    rw [d]
    exact gx _
  refine emit p.sys q.sys g ?_ ?_ ?_ ?_ ?_
  · intro X x
    obtain ⟨y,rfl⟩ := onto _ x
    change rk (q.tag (g (a.cls y))) = _
    rw [gx]
    exact a.pay b y
  · intro X
    change g (X:=X) ⊤ = ⊤
    rw [← a.top,gx,b.top]
  · intro X x y
    obtain ⟨x,rfl⟩ := onto _ x
    obtain ⟨y,rfl⟩ := onto _ y
    change g (a.cls x ⊔ a.cls y) = g (a.cls x) ⊔ g (a.cls y)
    rw [← a.sup,gx,gx,gx,b.sup]
  · intro X Y f x
    obtain ⟨x,rfl⟩ := onto _ x
    change g ((F.map f).push (a.cls x)) = (G.map f).push (g (a.cls x))
    rw [← a.map,gx,gx,b.map]
  · intro Y X x
    obtain ⟨x,rfl⟩ := onto _ x
    change g (p.cyl Y (a.cls x)) = q.cyl Y (g (a.cls x))
    rw [← a.cyl,gx,gx,b.cyl]

/-- Bounded spine on all objects (so present in a loom). -/
def Bounded (U : UFrame I) (A : I → Gear) (z : ∀ i, TFun L (A i).N) :=
  ∀ X, ∃ b, ∀ᶠ i in U.f, (A i).c.rank (z i X) ≤ b

include a in
lemma bounded : Bounded U A z := by
  intro X
  have t := a.rank (X:=X) (fun _ => ⊤)
  let b := (len C).sb (a.cls (X:=X) fun _ => ⊤) / p.W + 1
  have h := t.eventually (ge_mem_nhds (lt_add_one _))
  refine ⟨b, ?_⟩
  change ∀ᶠ i in U.f, (A i).c.size (X:=z i X) ⊤ / (A i).c.W ≤ b at h
  filter_upwards [h] with i hi
  rwa [Palet.size_top,mul_div_cancel_left₀ _ (A i).c.pos.ne'] at hi

namespace Bounded
variable (m : Bounded U A z) (l : Loom U A)
include m in
lemma mem (X) : l.P.mem (TFun.pi z X) := l.mem _ (m X)

abbrev run := l.P.liftT (TFun.pi z) (m.mem l)
abbrev dest := (m.run l).seq l.e
abbrev port := l.H.c.port.pull (m.dest l)

def wave : Broadcast U A z (m.port l) where
  cls {X} := l.knit (m.run l X)
  sup _ _ := l.sup _ _ _
  top X := by
    obtain ⟨y,h⟩ := l.onto (m.run l X) ⊤
    have k := l.sup (m.run l X) y (fun _ => ⊤)
    rw [h] at k
    simpa using! k
  rank _ := l.size _ _
  map f _ := (l.map ((m.run l).map f) _).symm
  cyl {X} Y x := by
    let d := m.run l
    change l.knit (d (X ⊗ₒ Y)) _ =
      l.H.c.map ((l.e.mul ..).hom ≫ₐ l.e.map (d.mul ..).hom)
        (l.H.c.wr (l.knit (d X) x) (l.e (d Y)))
    erw [Palet.map_seq, ← l.wr, l.map]
    rfl

lemma onto : (m.wave l).Surj := fun _ => l.onto _

end Bounded
end Broadcast
end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
