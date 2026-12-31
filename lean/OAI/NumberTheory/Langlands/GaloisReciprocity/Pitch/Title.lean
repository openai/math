module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Program
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Nests
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Mount

/-!
# Pitch aperture title and laws

A title is a program based on the mounted statics. Here we package the laws
used for weather and travel. All apply at an appropriate slot:

* anchor band d, slot profile F, watching (e.g. one or two pitches from d);
* width w strictly broad for F;
* prime p good;
* window endpoints a,b in primal coordinates (so slide from [-b,-a] in
  emitter view).

Change of band and pitch reindexing require no references to panes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections OrderDual

variable {R : Arith} (g : Geo) (k : Seat R g.K) (M : MountOp g.S R)

/-- Aperture cut from a ray algorithm: the title playing in this aperture. -/
def title (w : ℝ) (p : Nat.Primes) (a b : ℝ)
    (d : Arc) (F : Profile g.K.G) {A} (x : Ray g → g.S.Cut A) :
    k.Acut (M.r.tile A) w p a b :=
  program g k (M.r.tile A) w p a b d F (fun τ => toDual (M.trait (x τ)))

variable (p : Nat.Primes) (w : ℝ) (d : Arc) (F : Profile g.K.G)

structure TitleLaw : Prop where
  bot (a b A) : title g k M w p a b d F (A := A) ⊥ = ⊥
  top (a b A) : title g k M w p a b d F ⊤ = k.aper (M.r.tile A) w p a b F
  inf (a b) {A} (x y : Ray g → g.S.Cut A) :
    title g k M w p a b d F (x ⊓ y) = title g k M w p a b d F x ⊓ title g k M w p a b d F y
  sup (a b) {A} (x y : Ray g → g.S.Cut A) :
    title g k M w p a b d F (x ⊔ y) = title g k M w p a b d F x ⊔ title g k M w p a b d F y
  up {d'} (le : d ≤ d') (a b) {A} (x : Ray g → g.S.Cut A) :
    title g k M w p a b d F x = title g k M w p a b d' F x
  pitch (i : ℤ) (a b) {A} (x : Ray g → g.S.Cut A) :
    title g k M w p a b (pitched p d i) F (x ∘ rebase i) = title g k M w p a b d F x
  nest {G} (watch : Watches g.K p d G) (hw : G.mass < w)
    {a b} {A} (n : k.Nests (M.r.tile A) p a b G F) (x : Ray g → g.S.Cut A) :
    title g k M w p a b d F x ⊓ k.aper (M.r.tile A) w p a b G =
      title g k M w p a b d G x
  rad {q v} (hv : F.mass < v) (a b) {A} (r : k.Shuttle (M.r.tile A) q v w p F)
      (x : Ray g → g.S.Cut A) :
    k.radWin (M.r.tile A) q v w p a b (title g k M w p a b d F x) = title g k M v p a b d F x
  slide {a b a' b'} (ha : a' ≤ a) (hb : b' ≤ b)
      {A} (x : Ray g → g.S.Cut A) :
    k.slide (M.r.tile A) w p a b a' b' (title g k M w p a b d F x) =
      title g k M w p a' b' d F x ⊓ k.slide (M.r.tile A) w p a b a' b' ⊤
  translate {a b a' b'} {A}
      (φ : k.Acut (M.r.tile A) w p a b ≃o k.Acut (M.r.tile A) w p a' b')
      (sp : ∀ y, φ (k.sp (M.r.tile A) w p a b y) = k.sp (M.r.tile A) w p a' b' y)
      (el : ∀ (e : k.P.Eval p) y, e.elength (φ y) = e.elength y)
      (x : Ray g → g.S.Cut A) :
    φ (title g k M w p a b d F x) = title g k M w p a' b' d F x
  zoned (a b) {A} (x : Ray g → g.S.Cut A) :
    k.Zoned (M.r.tile A) w p a b F (title g k M w p a b d F x)

/-- At good primes, the title laws for any slot, watching and strictly broad. -/
def HasTitles (g : Geo) (k : Seat R g.K) (M : MountOp g.S R) : Prop :=
  ∀ {p}, g.K.good p → ∀ {d F}, Watches g.K p d F → ∀ {w}, F.mass < w →
    TitleLaw g k M p w d F

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
