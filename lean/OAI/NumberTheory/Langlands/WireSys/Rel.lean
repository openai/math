module

public import OAI.NumberTheory.Langlands.WireSys.Sub

/-!
# Partial embeddings by relations

A rank-preserving relation closed under wire operations is functional
and gives an embedding on its domain.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WireSys
open scoped Ac

variable {C : Ac} [Tensor C]

structure Rel (S T : WireSys C) where
  rel : ∀ {X}, S.pred X → T.pred X → Prop
  top {X} : rel (⊤ : S.pred X) ⊤
  bot {X} : rel (⊥ : S.pred X) ⊥
  sup {X} {p q : S.pred X} {x y} : rel p x → rel q y → rel (p ⊔ q) (x ⊔ y)
  inf {X} {p q : S.pred X} {x y} : rel p x → rel q y → rel (p ⊓ q) (x ⊓ y)
  map {X Y} (f : Mor X Y) {p x} : rel p x → rel (S.map f p) (T.map f x)
  pre {X Y} (f : Mor X Y) {p x} : rel p x → rel (S.pre f p) (T.pre f x)
  cyl (Y) {X} {p : S.pred X} {x} : rel p x → rel (S.ten.cyl Y p) (T.ten.cyl Y x)
  rk_eq {X} {p : S.pred X} {x} : rel p x → rk p = rk x

variable {S T : WireSys C} {X : C}

namespace Rel
variable (R : S.Rel T)

def dom : S.Sub where
  mem p := ∃ x, R.rel p x
  top := ⟨_,R.top⟩
  bot := ⟨_,R.bot⟩
  sup := fun ⟨_,h⟩ ⟨_,k⟩ ↦ ⟨_,R.sup h k⟩
  inf := fun ⟨_,h⟩ ⟨_,k⟩ ↦ ⟨_,R.inf h k⟩
  map f := fun ⟨_,h⟩ ↦ ⟨_,R.map f h⟩
  pre f := fun ⟨_,h⟩ ↦ ⟨_,R.pre f h⟩
  cyl Y := fun ⟨_,h⟩ ↦ ⟨_,R.cyl Y h⟩

theorem dist_eq {p q : S.pred X} {x y} (h : R.rel p x) (k : R.rel q y) :
    dist p q = dist x y := by
  simp only [dist_eq_rdist, rdist, gap, R.rk_eq h, R.rk_eq k, R.rk_eq (R.inf h k),
    R.rk_eq (R.inf k h)]

theorem functional {p : S.pred X} {x y} (h : R.rel p x) (k : R.rel p y) : x = y :=
  dist_eq_zero.mp ((R.dist_eq h k).symm.trans (dist_self _))

theorem exists_emb :
    ∃ f : R.dom.sys.Emb T, ∀ {X} (p : R.dom.sys.pred X), R.rel (R.dom.incl p) (f p) := by
  choose g hg using show ∀ Y (p : R.dom.sys.pred Y), ∃ x, R.rel (R.dom.incl p) x from
    fun _ p ↦ p.property
  exact ⟨{
    app := g _
    app_top := R.functional (hg _ _) R.top
    app_bot := R.functional (hg _ _) R.bot
    app_sup p q := R.functional (hg _ _) (R.sup (hg _ p) (hg _ q))
    app_inf p q := R.functional (hg _ _) (R.inf (hg _ p) (hg _ q))
    app_map f p := R.functional (hg _ _) (R.map f (hg _ p))
    app_pre f p := R.functional (hg _ _) (R.pre f (hg _ p))
    app_cyl Y _ p := R.functional (hg _ _) (R.cyl Y (hg _ p))
    rk_app p := (R.rk_eq (hg _ p)).symm }, hg _⟩

end Rel
end OAI.NumberTheory.Langlands.WireSys
