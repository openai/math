module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Solver

/-!
# Derived rules on Surface/Deep feeds; changing chambers; signed acquisition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

open Stereo

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I Z : Type}

section Basic

variable {M : Machine I} {p : Lamps M} {s : Station I} {r r' : Recipe s.U p Z}
variable {W P : Qty → Prop}

theorem Switch.change_recipe (e : Meets s W r r') {hard nodes}
    (w : Switch s r W hard nodes) : Switch s r' W hard nodes := by
  intro _ _ _ _ _ _ _ _ _ _ x h g i z
  rw [← e x h, ← e x g]
  exact w x h g i z

theorem Backs.mono {x : Lot K I} {ink : Inlay x Z} {r : Recipe x.U x.v.lamp Z}
    (h : Backs W ink r) (p : ∀ q, P q → W q) : Backs P ink r :=
  fun t v w => h t v (p _ w)

variable [GeneralizedBooleanAlgebra Z]

theorem good_mono {f} (h : Recipe.Good s r W f) (p₀ : ∀ q, P q → W q) :
    Recipe.Good s r P f where
  earns w := h.earns (p₀ _ w)
  sends a b c := h.sends (p₀ _ a) b (p₀ _ c)

theorem Live.mono (h : Live s r W) (p₀ : ∀ q, P q → W q) :
    Live s r P := by
  obtain ⟨f,g,c⟩ := h
  exact ⟨f,good_mono g p₀,fun z => (c z).mono fun q => p₀ q⟩

theorem lasts_mono {v : Viewer M} {r : Recipe s.U v.lamp Z} {u}
    (h : r.Lasts s v W u) (p : ∀ q, P q → W q) :
    r.Lasts s v P u := by
  intro d y g n φ hφ x b w c a loc
  have k := h d y g n φ hφ x b ⟨p _ w.1,w.2⟩ c a loc
  exact ⟨fun i j e => ⟨(k.edges i j e).sends,(k.edges i j e).carries⟩,k.clears⟩

end Basic

variable [GeneralizedBooleanAlgebra Z]
variable {S : Theme I} {x : Years K S} {U : UFrame I} {m : S.Records}

section Twins

variable {t : Twin} {σ τ : Strait t} {r : Recipe U (x.lamp m) Z}
variable {ink : Inlay (x.harbor U t.face m) Z}

theorem Kept.mono (h : Kept σ m r) (p : σ.Covers τ) : Kept τ m r :=
  ⟨lasts_mono h.left p,lasts_mono h.right p,lasts_mono h.both p⟩

theorem Active.level (h : Active σ m r) : Level σ m r := ⟨h.live,h.kept⟩

theorem Active.mono (h : Active σ m r) (p : σ.Covers τ) : Active τ m r :=
  ⟨h.live.mono p,h.kept.mono p,Switch.mono h.switching p id (fun _ _ => id)⟩

theorem Hot.mono (h : Hot σ m r) (p : σ.Covers τ) : Hot τ m r :=
  ⟨h.live.mono p,Switch.mono h.wavy p id (fun _ _ => id)⟩

theorem Signed.hot (h : Signed σ τ m ink r) : Hot τ m r :=
  ⟨h.active.live.mono h.covers,h.wavy⟩

theorem Signed.raise {τ' : Strait t} (h : Signed σ τ m ink r) (p : τ.Covers τ') :
    Signed σ τ' m ink r :=
  ⟨fun q w => h.covers q (p _ w),h.active,(h.hot.mono p).wavy,h.backs.mono p⟩

theorem Active.sign {l : Recipe U (x.lamp m) Z} (hi : Hot τ m r)
    (bk : Backs τ.Wide ink r)
    (g : σ.Covers τ) (f : FloatsHere (x.harbor U t.face m))
    (lo : Active σ m l) (e : Meets (m.station U t.face) τ.Wide r l) :
    Signed σ τ m ink l := by
  refine ⟨g,lo,Switch.change_recipe e hi.wavy,?_⟩
  intro a valid wide z
  obtain ⟨_,s⟩ := f a valid
  exact (bk a valid wide z).trans (e wide s z)

variable {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J} {n : T.Records}
variable {r' : Recipe V (y.lamp n) Z}

section Span
variable {u : Twin} {σ' τ' : Strait u} {ink' : Inlay (y.harbor V u.face n) Z}
variable {f : Feed (x.harbor U t.face m) (y.harbor V u.face n) Z}

theorem SpanLow.signed (p : SpanLow t u f) (g : σ.Zone τ) (g' : σ'.Zone τ')
    (low : ∀ q, σ.Wide q → σ'.Wide q) (high : ∀ q, τ.Wide q → τ'.Wide q)
    (a : Signed σ τ m ink r) (b : Signed σ' τ' n ink' r')
    (s : f.sail τ.Wide ink ink') : f.cross σ.Wide r r' :=
  p.lower g g' low high a.active.level b.active.level
    (p.high a.hot.live (b.hot.live.mono high) a.backs (b.backs.mono high) s)
end Span

variable {f : Feed (x.harbor U t.face m) (y.harbor V t.face n) Z}
variable {ink' : Inlay (y.harbor V t.face n) Z}

theorem Surface.pull_hot (p : Surface f) (h : Hot τ n r') (b : Backs τ.Wide ink' r')
    (s : f.sail τ.Wide ink ink') :
    ∃ r, Hot τ m r ∧ Backs τ.Wide ink r ∧ f.cross τ.Wide r r' := by
  obtain ⟨r,l,b,c,e,_⟩ := p.pull h.live b s (fun _ w => w.1)
  exact ⟨r,⟨l,e _ h.wavy⟩,b,c⟩

variable (p : Deep t f)
include p

theorem Deep.signed_cross (g : σ.Zone τ)
    (a : Signed σ τ m ink r) (b : Signed σ τ n ink' r')
    (s : f.sail τ.Wide ink ink') : f.cross σ.Wide r r' :=
  p.toSpanLow.signed g g (fun _ => id) (fun _ => id) a b s

theorem Deep.signed_back (g : σ.Zone τ)
    (b : Signed σ τ n ink' r')
    (s : f.sail τ.Wide ink ink') :
    ∃ l, Signed σ τ m ink l ∧ f.cross σ.Wide l r' := by
  obtain ⟨r,h,k,c⟩ := p.toSurface.pull_hot b.hot b.backs s
  obtain ⟨l,a,e,d⟩ := p.gain_on_source g h b.active c
  exact ⟨l,a.sign h k g.covers p.floats.1 e,d⟩

theorem Deep.signed_fwd (g : σ.Zone τ)
    (a : Signed σ τ m ink r)
    (h : Hot τ n r') (k : Backs τ.Wide ink' r')
    (s : f.sail τ.Wide ink ink') :
    ∃ l, Signed σ τ n ink' l ∧ Meets (n.station V t.face) τ.Wide r' l ∧
      f.cross σ.Wide r l := by
  obtain ⟨l,b,e,d⟩ := p.gain_on_target g a.active h (p.high a.hot.live h.live a.backs k s)
  exact ⟨l,b.sign h k g.covers p.floats.2 e,e,d⟩

end Twins

section Unary
variable {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J} {n : T.Records}
variable {r' : Recipe V (y.lamp n) Z}

variable {F : Face} {σ τ : Bay F} {r : Recipe U (x.lamp m) Z}
variable {ink : Inlay (x.harbor U F m) Z} {ink' : Inlay (y.harbor V F n) Z}
variable {f : Feed (x.harbor U F m) (y.harbor V F n) Z}

theorem ULit.hot (h : ULit σ m r) : UHot σ m r := ⟨h.live,h.wavy⟩

theorem UHot.mono (h : UHot σ m r) (w : ∀ q, τ.Wide q → σ.Wide q) :
    UHot τ m r :=
  ⟨h.live.mono w,Switch.mono h.wavy w id (fun _ _ => id)⟩

theorem ULit.mono (h : ULit σ m r) (w : ∀ q, τ.Wide q → σ.Wide q) :
    ULit τ m r :=
  ⟨h.live.mono w,lasts_mono h.kept w,(h.hot.mono w).wavy⟩

theorem Surface.pull_uhot (p : Surface f) (h : UHot σ n r') (b : Backs σ.Wide ink' r')
    (s : f.sail σ.Wide ink ink') :
    ∃ r, UHot σ m r ∧ Backs σ.Wide ink r ∧ f.cross σ.Wide r r' := by
  obtain ⟨r,l,b,c,_,e⟩ := p.pull h.live b s (fun _ w => w.1)
  exact ⟨r,⟨l,e h.wavy⟩,b,c⟩

theorem UDeep.pull_lit (p : UDeep f) (sound : σ.Sound) (h : ULit σ n r')
    (b : Backs σ.Wide ink' r') (s : f.sail σ.Wide ink ink') :
    ∃ r, ULit σ m r ∧ Backs σ.Wide ink r ∧ f.cross σ.Wide r r' := by
  obtain ⟨r,g,b,c⟩ := p.toSurface.pull_uhot h.hot b s
  exact ⟨r,⟨g.live,(p.keep sound g h.hot c).mpr h.kept,g.wavy⟩,b,c⟩

end Unary

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
