module

public import OAI.NumberTheory.Langlands.WireSys.UL

/-!
# Nested limits of wire systems
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WireSys.UL
open Filter

variable {C : Ac} [Tensor C]
variable {I : Type*} {U : UFrame I}
variable {T : I → WireSys C} {R : WireSys C}

/-- Flatten in the presence of an assembly principle: representatives coming
from global input already suffice to surject onto families of inner limits. -/
def nest {J : I → Type*} {K : Type*}
    {V : ∀ i, UFrame (J i)} {W : UFrame K} {S : K → WireSys C}
    (P : UL U T R)
    (cell : ∀ i, J i → K)
    (lim : ∀ {p : K → Prop}, (∀ᶠ i in U.f, ∀ᶠ j in (V i).f, p (cell i j)) → ∀ᶠ k in W.f, p k)
    (Q : ∀ i, UL (V i) (fun j => S (cell i j)) (T i))
    (a : ∀ {X} (p : ∀ i, (T i).pred X), ∃ x : ∀ k, (S k).pred X,
      ∀ i, (Q i).cls (fun j => x (cell i j)) = p i) :
    UL W S R where
  cls x := P.cls fun i => (Q i).cls (fun j => x (cell i j))
  surj z := by
    obtain ⟨p, rfl⟩ := P.surj z
    obtain ⟨x,h⟩ := a p
    exact ⟨x, congrArg _ (funext h)⟩
  tendsto_len x s hs := by
    refine lim ?_
    let y i := (Q i).cls (fun j => x (cell i j))
    filter_upwards [(P.tendsto_len y).eventually (eventually_eventually_nhds.mpr hs)] with i hi
    exact ((Q i).tendsto_len _).eventually hi
  cls_top := (congrArg _ (funext fun i => (Q i).cls_top)).trans P.cls_top
  cls_bot := (congrArg _ (funext fun i => (Q i).cls_bot)).trans P.cls_bot
  cls_sup x y :=
    (congrArg _ (funext fun i => (Q i).cls_sup _ _)).trans (P.cls_sup _ _)
  cls_inf x y :=
    (congrArg _ (funext fun i => (Q i).cls_inf _ _)).trans (P.cls_inf _ _)
  cls_map f _ :=
    (congrArg _ (funext fun i => (Q i).cls_map f _)).trans (P.cls_map _ _)
  cls_pre f _ :=
    (congrArg _ (funext fun i => (Q i).cls_pre f _)).trans (P.cls_pre _ _)
  cls_cyl Y _ _ :=
    (congrArg _ (funext fun i => (Q i).cls_cyl Y _)).trans (P.cls_cyl _ _)

/-- Flatten a pair of nested ultralimits. -/
def prod {J : Type*} {V : UFrame J} {S : I × J → WireSys C}
    (P : UL U T R) (Q : ∀ i, UL V (fun j => S (i,j)) (T i)) :
    UL (U.prod V) S R :=
  P.nest Prod.mk (fun h => h) Q fun p => by
    choose x hx using fun i => (Q i).surj (p i)
    exact ⟨fun z => x z.1 z.2,hx⟩

end OAI.NumberTheory.Langlands.WireSys.UL
