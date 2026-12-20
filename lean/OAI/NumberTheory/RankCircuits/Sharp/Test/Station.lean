module

public import OAI.NumberTheory.RankCircuits.Sharp.Encoder
public import OAI.NumberTheory.RankCircuits.Sharp.Test.Frozen
public import OAI.NumberTheory.RankCircuits.Sharp.Test.Tags

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Scene} {T : Tripods S} {P : Setup F S} {α β : Type}

/-- A continuation test at one place. -/
structure Station (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (T : Tripods S) (x : Desk P α) (v : FinPlace F) where
  Sym : Type
  [finite : Finite Sym]
  w : World S v.1 Sym
  pos : w.Forward
  sym : Sym → α
  carry : (x.world v).Carries id w sym

attribute [instance] Station.finite

variable {x : Desk P α} {y : Desk P β} {prev : β → α} {v : FinPlace F}

namespace Station

def u (s : Station K T x v) : Radio K S v.1 s.Sym :=
  ⟨T,s.w,s.pos⟩

def post (s : Station K T y v) (h : x.Carries id y prev) :
    Station K T x v where
  Sym := s.Sym
  w := s.w
  pos := s.pos
  sym := prev ∘ s.sym
  carry := (h v).trans (s.carry.comp prev)

variable [Probing P]

variable (K T) in
def home (x : Desk P α) (v : FinPlace F) : Station K T x v where
  Sym := α
  finite := x.finite
  w := x.world v
  pos := x.forward v
  sym := id
  carry := .refl _ _

end Station

variable {ι : K →+* F}

/-- Tagging persists at every station. -/
lemma Station.tagged [PrismAPI] (s : Station K T x v)
    {f : α → 𝓞 K} {b n} (h : PowerTag ι b n x f) :
    s.u.Tagged (v.2.comp ι) b n (f ∘ s.sym) :=
  (s.u.tagged_iff ..).mpr (fun G j inside =>
    (s.carry.comp f).tag (G.slab_cell j) (Stage.slab_pos G j).hBd (h v G j inside))

lemma tag_home [PrismAPI] [Probing P] {f : α → 𝓞 K} {b n}
    (h : ∀ v, (Station.home K T x v).u.Tagged (v.2.comp ι) b n f) :
    PowerTag ι b n x f :=
  fun v => ((Station.home K T x v).u.tagged_iff ..).mp (h v)

/-- Upgrade which propagates freeze judgments at any station. -/
structure Step (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (T : Tripods S) (x : Desk P α) (y : Desk P β) (prev : β → α) (cost : ℝ) :
    Prop where
  dom : y.Dom prev x id
  carry : x.Carries id y prev
  liquid (t : Ticket F α) : y.liquid (fun σ => (t σ).pull prev) ≤ x.liquid t
  loss : x.e - y.e ≤ cost
  clear v (s : Station K T y v) (h : s.u.R.Hue) :
    s.u.Frozen h (prev ∘ s.sym) → s.u.Frozen h s.sym

namespace Step

variable {γ : Type} {z : Desk P γ} {a b : ℝ}

lemma refl : Step K T x x id 0 where
  dom := Flow.Ctx.Dom.refl _ _
  carry := .refl _ _
  liquid t := by simp only [Test.pull_id,le_refl]
  loss := by simp
  clear _ _ _ := id

lemma mono (h : Step K T x y prev a) (le : a ≤ b) :
    Step K T x y prev b :=
  { h with loss := h.loss.trans le }

lemma trans {f : γ → β} (h : Step K T x y prev a) (g : Step K T y z f b) :
    Step K T x z (prev ∘ f) (a+b) where
  dom := (g.dom.comp prev).trans h.dom
  carry := h.carry.trans (g.carry.comp prev)
  liquid t := by
    simp only [← Test.pull_pull]
    exact (g.liquid (fun σ => (t σ).pull prev)).trans (h.liquid t)
  loss := by cash [g.loss,h.loss]
  clear v s hue e :=
    g.clear v s hue (h.clear v (s.post g.carry) hue e)

lemma upgrade [Probing P] (h : Step K T x y prev a) :
    Upgrade x y prev a where
  dom := h.dom
  carry := h.carry
  liquid := h.liquid
  loss := h.loss
  clear z f carry vanish v := by
    let s := Station.home K T z v
    exact (s.u.frozen_vanish f).mp <|
      h.clear v (s.post carry) s.u.zero <|
        (s.u.frozen_vanish (prev ∘ f)).mpr (vanish.world v)

end Step

end OAI.NumberTheory.RankCircuits.Sharp
