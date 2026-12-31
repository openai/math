module

public import OAI.NumberTheory.Langlands.WireSys.Rel
public import OAI.NumberTheory.Langlands.WireSys.UL

/-!
# Shadow relations

A (possibly partial) relation from sequences of cuts on fixed wires,
preserving wire operations, rank a limit of ranks. For example, arithmetic
passage on wires. This defines an embedding from any subsystem of the
wire ultraproduct whose cuts have shadows.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WireSys

open Filter Topology

variable {C : Ac} [Tensor C] {I : Type*}

structure Shadow (U : UFrame I) (S : I → WireSys C) (T : WireSys C) where
  cut : ∀ {X}, (∀ i, (S i).pred X) → T.pred X → Prop
  top {X} : cut (fun _ ↦ ⊤) (⊤ : T.pred X)
  bot {X} : cut (fun _ ↦ ⊥) (⊥ : T.pred X)
  sup {X} {x y} {p q : T.pred X} : cut x p → cut y q → cut (fun i ↦ x i ⊔ y i) (p ⊔ q)
  inf {X} {x y} {p q : T.pred X} : cut x p → cut y q → cut (fun i ↦ x i ⊓ y i) (p ⊓ q)
  map {X Y} (f : Mor X Y) {x p} : cut x p → cut (fun i ↦ (S i).map f (x i)) (T.map f p)
  pre {X Y} (f : Mor X Y) {x p} : cut x p → cut (fun i ↦ (S i).pre f (x i)) (T.pre f p)
  cyl (Y) {X} {x} {p : T.pred X} :
    cut x p → cut (fun i ↦ (S i).ten.cyl Y (x i)) (T.ten.cyl Y p)
  tendsto_rk {X} {x} {p : T.pred X} :
    cut x p → Tendsto (fun i ↦ rk (x i)) U.f (𝓝 (rk p))

namespace Shadow

variable {U : UFrame I} {S : I → WireSys C} {T A : WireSys C}
  (L : Shadow U S T) (Q : UL U S A)

def rel : A.Rel T where
  rel a p := ∃ x, Q.cls x = a ∧ L.cut x p
  top := ⟨_,Q.cls_top,L.top⟩
  bot := ⟨_,Q.cls_bot,L.bot⟩
  sup := by
    rintro _ _ _ _ _ ⟨_,rfl,h⟩ ⟨_,rfl,k⟩
    exact ⟨_,Q.cls_sup ..,L.sup h k⟩
  inf := by
    rintro _ _ _ _ _ ⟨_,rfl,h⟩ ⟨_,rfl,k⟩
    exact ⟨_,Q.cls_inf ..,L.inf h k⟩
  map f := by
    rintro _ _ ⟨_,rfl,h⟩
    exact ⟨_,Q.cls_map ..,L.map _ h⟩
  pre f := by
    rintro _ _ ⟨_,rfl,h⟩
    exact ⟨_,Q.cls_pre ..,L.pre _ h⟩
  cyl Y := by
    rintro _ _ _ ⟨_,rfl,h⟩
    exact ⟨_,Q.cls_cyl ..,L.cyl _ h⟩
  rk_eq := by
    rintro _ _ _ ⟨_,rfl,h⟩
    exact tendsto_nhds_unique (Q.tendsto_rk _) (L.tendsto_rk h)

theorem exists_emb (V : A.Sub)
    (h : ∀ {X} (x : ∀ i, (S i).pred X), V.mem (Q.cls x) → ∃ p, L.cut x p) :
    ∃ e : V.sys.Emb T, ∀ {X} (x : ∀ i, (S i).pred X) (y : V.sys.pred X),
      Q.cls x = V.incl y → ∀ p, L.cut x p ↔ e y = p := by
  have le : V ≤ (L.rel Q).dom := by
    intro X a ha
    obtain ⟨x,rfl⟩ := Q.surj a
    obtain ⟨_,hx⟩ := h x ha
    exact ⟨_,x,rfl,hx⟩
  obtain ⟨e,he⟩ := (L.rel Q).exists_emb
  refine ⟨e.comp (Sub.inclusion le), fun x y hy p ↦ ?_⟩
  have eq p (hp : L.cut x p) := (L.rel Q).functional
    (he (Sub.inclusion le y)) (x := _) (y := p) ⟨x,hy,hp⟩
  obtain ⟨q,hq⟩ := h x (hy.symm ▸ V.incl_mem y)
  exact ⟨eq p, fun ep ↦ ((eq q hq).symm.trans ep) ▸ hq⟩

end OAI.NumberTheory.Langlands.WireSys.Shadow
