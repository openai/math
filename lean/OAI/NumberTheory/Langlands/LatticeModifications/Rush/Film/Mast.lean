module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Seat
public import OAI.NumberTheory.Langlands.PaymentCollect

/-!
# At the masthead
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Travel Emission _root_.CategoryTheory Filter Lab
open scoped Ac

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y y' : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
variable {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {T' : J → Terrain l y'} {W : J → ℝ}
  {d : q.Dials} {γ : TempoBand (stage V)}


variable {δ : TempoBand frame} {t : Terrain l y} {t' : Terrain l y'} {w : ℝ}

structure Top (q : Film l K S) (c F : Face) (t : Terrain l y) (u : Deck frame)
    (m : (S.theme Index).Records) : Prop where
  under : u.Under F
  pace : ∀ a ∈ u, a.tempo = tempo
  covers : u.Covers c
  ok : (q.patch fun _ => t).OK u m

lemma Site.ground (e : q.Site δ d s F t w) (ne : c.Nonempty) (sub : c ⊆ F) :
    (q.years fun _ => w).Ground δ (d.buttons _) s (q.patch fun _ => t) c F :=
  ⟨e.sunrise,ne,sub⟩

variable {i j : (S.theme Index).Pad frame}

lemma Site.seat (e : q.Site δ d s F t w) (sub : c ⊆ F) :
    q.Seat c F t (q.pad F t) :=
  ⟨rfl,⟨sub,fun _ b => b⟩,(e.pad sub).works⟩

lemma Seat.sub (a : q.Seat c F t i) : c ⊆ F := a.pal.1.trans a.pal.2

lemma Seat.top (a : q.Seat c F t i) (ne : c.Nonempty) (e : q.Site δ d s F t w) :
    q.Top c F t {i.card} i.data where
  under := ((e.ground ne a.sub).over (a.fits e.time)).toUnder
  pace := by intro _ h; exact (Finset.mem_singleton.mp h).symm ▸ a.pace
  covers _ b := (Finset.mem_singleton.mp b).symm ▸ a.pal.1
  ok := a.ok

open scoped Classical in
lemma Site.pair (e : q.Site δ d s F t w) (ne : c.Nonempty) {m}
    (u : (q.patch fun _ => t).Tile δ c F i j m)
    (a : q.Seat c F t i) (b : q.Seat c F t j) :
    q.Top c F t {i.card,j.card} m where
  under := ((e.ground ne a.sub).pair u).toUnder
  pace := by
    intro k hk
    rcases Finset.mem_insert.mp hk with h|h
    · exact h.symm ▸ a.pace
    · exact (Finset.mem_singleton.mp h).symm ▸ b.pace
  covers := by
    intro k hk
    rcases Finset.mem_insert.mp hk with h|h
    · exact h.symm ▸ a.pal.1
    · exact (Finset.mem_singleton.mp h).symm ▸ b.pal.1
  ok := u.station.works

variable [Serre.Available.{0}] {D : Depot K}

/-- An arbitrary earnings assignment. -/
abbrev Hue (q : Film l K S) (D : Depot K) (c : Face) (w : ℝ) :=
  Deck frame → ∀ m, (D.Venue frame (q.years fun _ => w) c m).C.Obj → ℂ

structure Mast (q : Film l K S) (D : Depot K) (c F : Face) (t : Terrain l y) (w : ℝ)
    (v : q.Hue D c w) : Prop where
  wage {u m} : q.Top c F t u m →
    IsCharge (C := (D.Venue frame (q.years fun _ => w) c m).C.triCat) (v u m)
  pays {u m z n} : q.Top c F t u m → q.Top c F t z n →
    u ⊆ z → Theme.Agree u m n →
    Theme.Records.Augment frame c m c n 1 →
    (D.incl frame (q.years fun _ => w) c m n).pull (v z n) = v u m

variable [Theme.GrowLaw]
namespace Mast

variable {v : q.Hue D c w}
variable (h : q.Mast D c F t w v) (e : q.Site δ d s F t w) (ne : c.Nonempty)
    (law : D.BasicLaw)
include h e ne law

open scoped Classical in
lemma tile {m}
    (a : q.Seat c F t i) (b : q.Seat c F t j)
    (u : (q.patch fun _ => t).Tile δ c F i j m) :
    (D.walk (q.years fun _ => w) (q.patch fun _ => t) c F i j).pull
        (v {j.card} j.data) = v {i.card} i.data := by
  have p := e.pair ne u a b
  have s := (e.ground ne a.sub).step law u
  rw [← h.pays (b.top ne e) p (by simp) u.agree₂ s.right.aug, ← (h.wage p).pull_comp, s.eq]
  exact h.pays (a.top ne e) p (by simp) u.agree₁ s.left.aug

theorem walk (a : q.Seat c F t i) (b : q.Seat c F t j) :
    (D.walk (q.years fun _ => w) (q.patch fun _ => t) c F i j).pull
        (v {j.card} j.data) = v {i.card} i.data := by
  have g := e.ground ne a.sub
  have eq := a.pace.trans b.pace.symm
  obtain ⟨k,hk,_,⟨_,u⟩,_,v⟩ := g.corner_same (a.fits e.time) (b.fits e.time) eq
  have d : q.Seat c F t k := ⟨hk.trans b.pace,u.tgt.pal,u.tgt.works⟩
  rw [← h.tile e ne law b d v, ← (h.wage (d.top ne e)).pull_comp,
    (g.tracks law).comp u.src v.src u.tgt eq.le hk.ge]
  exact h.tile e ne law a d u

end Mast
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
