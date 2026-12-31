module

public import OAI.NumberTheory.Langlands.PPHom
public import OAI.NumberTheory.Langlands.RawPP.Closed.PPClosed

/-! # Closed relations -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.RawPP
open scoped Ac

universe u
variable {C : Ac.{u}}

structure SpanRel (S T : RawPP C) where
  holds {X} : S.pred X → T.pred X → Prop
  top {X} : holds (⊤ : S.pred X) ⊤
  bot {X} : holds (⊥ : S.pred X) ⊥
  sup {X} {p q : S.pred X} {u v} : holds p u → holds q v → holds (p ⊔ q) (u ⊔ v)
  inf {X} {p q : S.pred X} {u v} : holds p u → holds q v → holds (p ⊓ q) (u ⊓ v)
  map {X Y} (f : Mor X Y) {p u} : holds p u → holds (S.map f p) (T.map f u)
  pre {X Y} (f : Mor X Y) {p u} : holds p u → holds (S.pre f p) (T.pre f u)

namespace SpanRel

variable {S T : RawPP C} (r s : S.SpanRel T)

def pull {D : Ac.{u}} (G : AF D C) : (S.pull G).SpanRel (T.pull G) where
  holds := r.holds
  top := r.top
  bot := r.bot
  sup := r.sup
  inf := r.inf
  map f := r.map (G.map f)
  pre f := r.pre (G.map f)

def both : S.SpanRel T where
  holds p u := r.holds p u ∧ s.holds p u
  top := ⟨r.top,s.top⟩
  bot := ⟨r.bot,s.bot⟩
  sup h k := ⟨r.sup h.1 k.1,s.sup h.2 k.2⟩
  inf h k := ⟨r.inf h.1 k.1,s.inf h.2 k.2⟩
  map {_ _} f {_ _} h := ⟨r.map f h.1,s.map f h.2⟩
  pre {_ _} f {_ _} h := ⟨r.pre f h.1,s.pre f h.2⟩

def comap {U V : RawPP C} (i : U.Hom S) (j : V.Hom T) : U.SpanRel V where
  holds p u := r.holds (i p) (j u)
  top {_} := by rw [i.app_top,j.app_top]; exact r.top
  bot {_} := by rw [i.app_bot,j.app_bot]; exact r.bot
  sup h k := by rw [i.app_sup,j.app_sup]; exact r.sup h k
  inf h k := by rw [i.app_inf,j.app_inf]; exact r.inf h k
  map {_ _} f {_ _} h := by rw [i.app_map,j.app_map]; exact r.map f h
  pre {_ _} f {_ _} h := by rw [i.app_pre,j.app_pre]; exact r.pre f h

def domain : S.Closed where
  mem p := ∃ u, r.holds p u
  top := ⟨_,r.top⟩
  bot := ⟨_,r.bot⟩
  sup := by rintro _ _ _ ⟨_,h⟩ ⟨_,k⟩; exact ⟨_,r.sup h k⟩
  inf := by rintro _ _ _ ⟨_,h⟩ ⟨_,k⟩; exact ⟨_,r.inf h k⟩
  map {_ _} f {_} h := h.elim fun _ h' => ⟨_,r.map f h'⟩
  pre {_ _} f {_} h := h.elim fun _ h' => ⟨_,r.pre f h'⟩

end SpanRel
end OAI.NumberTheory.Langlands.RawPP
