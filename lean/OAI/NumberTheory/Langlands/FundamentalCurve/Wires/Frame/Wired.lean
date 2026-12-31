module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Clean

/-!
# Amplification on all models

The standard construction also has point/lens models, read from
streams of generic operators (only streams with a finite common
support are needed). We isolate the input used for movements. In the
principal application
(`Game`) all models are generic, read using constant streams; the
user-facing condition simplifies to `Amplifies`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame
open Shadow
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} {P : Pool W.Live} {d : Model k P} {M : Type}

/-- Background accepts amplification and clear identification. -/
def Amplifies (F : W.Frame d) (B : Stage (fun _ : M => d)) : Prop :=
  ∀ (w v : P.Word) (Y : W.C) (e : IsoA (w.obj ⊗ₒ Y) v.obj), 0 < W.size Y → W.score.Clear e.hom →
    ∀ f : M → Mor w.obj w.obj, (fun a => F.put w (f a)) ∈ B.bg w.rows →
      (fun a => F.put v (e.inv ≫ₐ f a ▷ₐ Y ≫ₐ e.hom)) ∈ B.bg v.rows

/-- Background contains all clear endomorphisms. -/
def HasClear (F : W.Frame d) (B : Stage (fun _ : M => d)) : Prop :=
  ∀ (w : P.Word) (x : Mor w.obj w.obj), W.score.Clear x → (fun _ => F.put w x) ∈ B.bg w.rows

/-- A model read from streams in the generic one. The generic case
itself uses constant streams. -/
structure Reader (F : W.Frame d) (m : Model k P) where
  rep : (ℕ → d.R) → m.R → Prop
  unique {f x y} : rep f x → rep f y → x = y
  scalar (b) : rep (fun _ => algebraMap k _ b) (algebraMap k _ b)
  add {f g x y} : rep f x → rep g y → rep (f + g) (x + y)
  mul {f g x y} : rep f x → rep g y → rep (f * g) (x * y)
  move {f x} : rep f x → ∀ p, rep (fun i => d.move p (f i)) (m.move p x)
  bound {f x} : rep f x → ∃ s, ∀ i, f i ∈ d.onWord s
  word {x s} : x ∈ m.onWord s ↔ ∃ f, rep f x ∧ ∀ i, f i ∈ d.onWord s
  clear (w : P.Word) (x) : W.score.Clear x → ∃ y, rep (fun _ => F.put w x) y

variable {F : W.Frame d} {m : M → Model k P}

/-- Compatible output maps on the models for a given row map. -/
def Compatible (R : (a : M) → F.Reader (m a)) (σ : P.I → P.I)
    (g : (a : M) → (m a).R →ₐ[k] (m a).R) : Prop :=
  ∃ h : d.R →ₐ[k] d.R, F.Clean σ h ∧
    ∀ a, ∀ ⦃f x⦄, (R a).rep f x → (R a).rep (fun i => h (f i)) (g a x)

open scoped Classical in
/-- Background accepts compatible amplifications. -/
def ReaderAmplifies (R : (a : M) → F.Reader (m a)) (B : Stage m) : Prop :=
  ∀ ⦃σ g⦄, Compatible R σ g → ∀ ⦃s x⦄, x ∈ B.bg s →
    (fun a => g a (x a)) ∈ B.bg (s.image σ)

/-- Background contains all clear endomorphisms. -/
def ReaderHasClear (R : (a : M) → F.Reader (m a)) (B : Stage m) : Prop :=
  ∀ (w : P.Word) (x : Mor w.obj w.obj), W.score.Clear x →
    ∃ y ∈ B.bg w.rows, ∀ a, (R a).rep (fun _ => F.put w x) (y a)

def genericReader (F : W.Frame d) : F.Reader d where
  rep f x := ∀ i, f i = x
  unique hx hy := (hx 0).symm.trans (hy 0)
  scalar _ _ := rfl
  add hx hy i := congrArg₂ _ (hx i) (hy i)
  mul hx hy i := congrArg₂ _ (hx i) (hy i)
  move hx _ i := congrArg _ (hx i)
  bound {f x} hx := (d.cover x).imp fun _ h i => (hx i).symm ▸ h
  word := ⟨fun h => ⟨_, fun _ => rfl, fun _ => h⟩,
    by rintro ⟨_,hx,h⟩; exact hx 0 ▸ h 0⟩
  clear _ _ _ := ⟨_, fun _ => rfl⟩

