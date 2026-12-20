/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ink.Postage
public import OAI.NumberTheory.RankCircuits.Torque.Toll.Token
public import OAI.NumberTheory.RankCircuits.Pas.Packet
public import OAI.NumberTheory.RankCircuits.Assembly.Cab

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
set_option synthInstance.maxSize 4096


open VF Square Igneous Freeze ScaleSeq Pas Assembly
open scoped Square.CastFees

variable {z : Archive} {s : Slot}


namespace Ink

/-- Narrow. -/
@[trop_unfold] def Ready (s : Slot) :=
  s.Good (QS 200000) ∧ s.ell ≺ 1 ∧ (s.self / s.mu)^10 ≼ packetLog

/-- Calm threshold. -/
@[trop_unfold] def flood (z : Archive) (s : Slot) :=
  z.main.G.res (s.mu * hsqrt packetLog)

variable [PlaceAPI]


/-- Vertical moves used to test scalar stability, optionally of short fare. -/
def Test (z : Archive) (s : Slot) (short : Bool)
    (f : z.main.X s ⟶ₕ z.main.X s) :=
  f = Hom.id _ ∨ ∃ (p : HPrime) (i : ℕˢ), pin.Mod (z.main.fare p i) ∧
    (short = true → z.main.fare p i ≤ s.mu) ∧
    f = z.main.ver s (z.main.powMat p i)

def Travels (z : Archive) (s : Slot) (short : Bool) (X Y : (z.main.X s).Flag) :=
  ∀ f, Test z s short f → pin.Tiny (X.leak f Y)

/-- A pin-regular flag respecting freight. -/
structure Still (z : Archive) (s : Slot) (X : (z.main.X s).Flag) : Prop where
  fits : X.Fits pin
  travels : Travels z s false X X


/-- A backing calm representative (plus inner witness for its
lens fidelity). -/
structure Back (z : Archive) (s : Slot) (X lo hi : (z.main.X s).Flag) : Prop extends Still z s X where
  lower : Travels z s true lo hi
  upper : Travels z s true hi X
  close : gS.Tiny (lo.d₁ X)
  calm : (z.fixture.bank s).Calm (flood z s) hi

/-- In the normalized d₁ closure through standard part. -/
structure Floats (z : Archive) (s : Slot) (X : (z.main.X s).Flag) : Prop extends Still z s X where
  approx (e : z.main.G.R) : 0 < e → 1 ≼ e →
    ∃ X' lo hi, Back z s X' lo hi ∧ X.nd₁ X' ≤ e

/-- An affordable stable gate direction. -/
structure Paid (z : Archive) (s : Slot) (H : (z.main.X s).Flag) : Prop where
  cheap : (z.fixture.bank s).Cheap (flood z s) H
  travels : Travels z s false H H

/-- A stable exchange gate. -/
structure Toll (z : Archive) (s : Slot) (H : (z.main.X s ×ₕ z.main.X s).Flag) : Prop where
  within : H.Within 0 1
  cheap : (z.fixture.bank s ×ᵥ z.fixture.bank s).Cheap (flood z s) H
  steady : ∀ f, Test z s false f → H.leak (f.prod f) H = 0

/-- Iso commutation condition. -/
def Vertical (z : Archive) (s : Slot) (u : (z.main.X s).Aut) :=
  ∀ f, Test z s false f → f.comp u.hom = u.hom.comp f


variable {X X' Y Y' H : (z.main.X s).Flag}
  {Z : (z.main.X s ×ₕ z.main.X s).Flag} {b : Bool}
  {u : (z.main.X s).Aut}

open Exchange

section
omit [PlaceAPI]

lemma Test.full {f} (h : Test z s b f) : Test z s false f := by
  rcases h with h | ⟨p,i,m,_,e⟩
  · exact .inl h
  · exact .inr ⟨p,i,m,by simp,e⟩

lemma Travels.short (t : Travels z s false X Y) : Travels z s b X Y :=
  fun _ h => t _ h.full

lemma Travels.add (a : Travels z s b X Y) (d : Travels z s b X' Y') :
    Travels z s b (X+X') (Y+Y') := by
  intro f h
  rtrop only [X.leak_add_add f Y X' Y', (X+X').leak_nonneg f (Y+Y'), a f h, d f h]

lemma Travels.move (a : Travels z s b X Y) (v : Vertical z s u) :
    Travels z s b (u.move X) (u.move Y) := by
  intro f h
  rw [Flag.leak_move_square _ _ _ _ _ (v _ h.full)]
  exact a f h

lemma Still.move (a : Still z s X) (v : Vertical z s u) : Still z s (u.move X) :=
  ⟨a.fits.map u.cutMap, a.travels.move v⟩

lemma Still.add (a : Still z s X) (d : Still z s Y) : Still z s (X+Y) :=
  ⟨a.fits.add d.fits, a.travels.add d.travels⟩

end


lemma Paid.still (a : Paid z s H) : Still z s H :=
  ⟨a.cheap.fits pin, a.travels⟩

lemma Paid.scale (a : Paid z s H) {c} (f : c ≼ (1 : ℝˢ)) :
    Paid z s (H.scale c) where
  cheap := a.cheap.scale f
  travels g h := by rw [Flag.leak_scale]; rtrop only [f, a.travels g h]

lemma Travels.exchange (a : Travels z s b X X') (d : Travels z s b Y Y')
    (t : Toll z s Z) (k m) : Travels z s b (snd X Y Z k m) (snd X' Y' Z k m) := by
  intro f h
  rtrop only [leak_snd f f X X' Y Y' Z (m := m) (t.steady f h.full),
    (snd X Y Z k m).leak_nonneg f (snd X' Y' Z k m),
    a f h, d f h]

lemma Still.exchange (a : Still z s X) (d : Still z s Y)
    (t : Toll z s Z) {k : ℝˢ} (p : 0 ≤ k) (f : k ≼ 1) :
    Still z s (snd X Y Z k) where
  fits := (radius X Y (mk := by trop) p t.within).2.fits d.fits (by trop)
  travels := a.travels.exchange d.travels t _ _

namespace Back

variable {x x' y y' : (z.main.X s).Flag}

lemma move (a : Back z s X x x') (v : Vertical z s u)
    (p : (z.fixture.bank s).pole (z.fixture.bank s) u.hom ≺ flood z s) :
    Back z s (u.move X) (u.move x) (u.move x') where
  toStill := a.toStill.move v
  lower := a.lower.move v
  upper := a.upper.move v
  close := by rw [Iso.d₁_move]; exact a.close
  calm := a.calm.move u a.calm.vol p

lemma add (a : Back z s X x x') (p : Paid z s H) :
    Back z s (X+H) (x+H) (x'+H) where
  toStill := a.toStill.add p.still
  lower := a.lower.add p.travels.short
  upper := a.upper.add p.travels.short
  close := by
    rtrop only [x.d₁_add_add X H H, (x+H).d₁_nonneg (X+H), H.d₁_self, a.close]
  calm := a.calm.add p.cheap

lemma exchange (a : Back z s X x x') (d : Back z s Y y y')
    (t : Toll z s Z) {k : ℝˢ} (p : 0 ≤ k) (f : k ≼ 1) :
    Back z s (snd X Y Z k) (snd x y Z k) (snd x' y' Z k) where
  toStill := a.toStill.exchange d.toStill t p f
  lower := a.lower.exchange d.lower t _ _
  upper := a.upper.exchange d.upper t _ _

  close := by
    rtrop only [d₁_snd x X y Y Z (m := by trop) p,
      (snd x y Z k).d₁_nonneg (snd X Y Z k), a.close, d.close]
  calm := (a.calm.exchange d.calm t.within t.cheap p f).2

lemma floats (a : Back z s X x x') : Floats z s X :=
  ⟨a.toStill, fun e p _ => ⟨_,_,_,a,by simpa [Flag.nd₁] using p.le⟩⟩

end Back


namespace Floats

lemma of_approx (a : Still z s X)
    (h : ∀ e : z.main.G.R, 0 < e → 1 ≼ e → ∃ Y, Floats z s Y ∧ X.nd₁ Y ≤ e) :
    Floats z s X where
  toStill := a
  approx e p m := by
    obtain ⟨Y, y, d⟩ := h (e/2) (by trop) (by trop)
    obtain ⟨B,_,_,b,f⟩ := y.approx (e/2) (by trop) (by trop)
    refine ⟨_,_,_,b,?_⟩
    unfold Flag.nd₁ at *
    trop only [d,f,X.unitPt.d₁_triangle Y.unitPt B.unitPt]

lemma move (a : Floats z s X) (v : Vertical z s u)
    (p : (z.fixture.bank s).pole (z.fixture.bank s) u.hom ≺ flood z s) :
    Floats z s (u.move X) where
  toStill := a.toStill.move v
  approx e pos m := by
    obtain ⟨_,_,_,b,d⟩ := a.approx e pos m
    exact ⟨_,_,_,b.move v p,by simpa [Flag.nd₁_eq] using d⟩

lemma add (a : Floats z s X) (p : Paid z s H) :
    Floats z s (X+H) where
  toStill := a.toStill.add p.still
  approx e pos m := by
    obtain ⟨B,_,_,b,d⟩ := a.approx e pos m
    refine ⟨_,_,_,b.add p,le_trans ?_ d⟩
    rw [Flag.nd₁_eq,Flag.nd₁_eq]
    exact div_le_div_of_nonneg_right (by simpa using X.d₁_add_add B H H)
      (z.main.X s).volumeUnit_pos.le


lemma exchange (a : Floats z s X) (j : Floats z s Y)
    (t : Toll z s Z) {k : ℝˢ} (p : 0 ≤ k) (f : k ≼ 1) :
    Floats z s (snd X Y Z k) where
  toStill := a.toStill.exchange j.toStill t p f
  approx e pos m := by
    obtain ⟨B,_,_,b,d⟩ := a.approx (e/2) (by trop) (by trop)
    obtain ⟨C,_,_,c,g⟩ := j.approx (e/2) (by trop) (by trop)
    refine ⟨_,_,_,b.exchange c t p f,?_⟩
    apply le_trans _ (show X.nd₁ B + Y.nd₁ C ≤ e from by trop)
    rw [Flag.nd₁_eq, Flag.nd₁_eq, Flag.nd₁_eq, ←add_div]
    exact div_le_div_of_nonneg_right (d₁_snd _ _ _ _ _ p) (z.main.X s).volumeUnit_pos.le
