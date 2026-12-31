module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Snap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Bridge
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Page
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Spell

/-!
# Warmup bridge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ArithmeticIntersections Packet

variable {t : Terrain} {A : Arith} {P : PrimePlaces A} {l : ℝ} {T : ETape P l}

namespace Atlas
variable {L : Page t l → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]

structure Importer (a : Atlas T L) (d : Desk t) extends Bridge L d.F.Single where
  weak {X} : a.Weak X → ∃ x, Has X x
  strong {X x} : Has X x → a.Sharp X → Strong d x
  horiz {X x} : Has X x → a.LitUp X → d.Horiz x
  splits {p n X Y Z x y z} : Has X x → Has Y y → Has Z z → a.Splits p n X Y Z →
    IsCompl x y → ∃ u v, d.sf u = x ∧ d.sf v = y ∧ d.Switch p n u v z

namespace Receive

abbrev Term (t : Terrain) (T : ETape P l) := PPTerm (dictionary t T).V Mat.one

variable (a : Atlas T L)
variable {d : Desk t} (s : Spell (dictionary t T) d)

def here (e : Term t T) (i) : L i :=
  a.post i ((edition t T).gen i.box i.w e)

abbrev there (e : Term t T) : d.F.Single := s.gen e

def Has (X : ∀ i, L i) (x : d.F.Single) : Prop := ∃ e, here a e = X ∧ there s e = x

lemma here_bot : here a .bot = ⊥ := by
  funext i
  exact map_bot (a.post i)

lemma there_bot : there s .bot = ⊥ := rfl

lemma here_top : here a .top = ⊤ := by
  funext i
  exact map_top (a.post i)

lemma there_top : there s .top = ⊤ := rfl

lemma here_sup (e f : Term t T) : here a (e.sup f) = here a e ⊔ here a f := by
  funext i
  exact (a.post i).map_sup' _ _

lemma there_sup (e f : Term t T) : there s (e.sup f) = there s e ⊔ there s f := rfl

lemma here_inf (e f : Term t T) : here a (e.inf f) = here a e ⊓ here a f := by
  funext i
  exact (a.post i).map_inf' _ _

lemma there_inf (e f : Term t T) : there s (e.inf f) = there s e ⊓ there s f := rfl

variable {s} (h : s.Records (edition t T) .broad)
include h

lemma pair (e f : Term t T) (r q c : ℝ)
    (k : ∀ i, r * rk (here a e i) + q * rk (here a f i) ≤ c) :
    r * rk (there s e) + q * rk (there s f) ≤ c := by
  let p : Bool → ℝ
    | true => r
    | false => q
  let g : Bool → Term t T
    | true => e
    | false => f
  have law := h.generic Finset.univ p g c
  simp only [Fintype.sum_bool, p, g] at law
  refine law (fun B hb => ?_)
  let i : Page t l := ⟨B,_,a.base B hb⟩
  let val (e : Term t T) : (T.S i.box i.w).Cut := (edition t T).gen B B.val.age e
  change r * rk (val e) + q * rk (val f) ≤ _
  rw [a.rk_post i (val e), a.rk_post i (val f), ← mul_assoc, ← mul_assoc q, ← add_mul]
  exact mul_le_mul_of_nonneg_right (k i) (a.vol i)

def bridge (h : s.Records (edition t T) .broad) : Bridge L d.F.Single where
  Has := Has a s
  bot := ⟨_, here_bot a, there_bot s⟩
  top := ⟨_, here_top a, there_top s⟩
  sup := by
    rintro _ _ _ _ ⟨e,rfl,rfl⟩ ⟨f,rfl,rfl⟩
    exact ⟨_, here_sup a e f, there_sup s e f⟩
  inf := by
    rintro _ _ _ _ ⟨e,rfl,rfl⟩ ⟨f,rfl,rfl⟩
    exact ⟨_, here_inf a e f, there_inf s e f⟩
  le := by
    rintro _ _ _ _ ⟨e,rfl,rfl⟩ ⟨f,rfl,rfl⟩ k
    have z := pair a h (e.sup f) f 1 (-1) 0
    rw [here_sup, sup_eq_right.mpr k, there_sup] at z
    simp only [one_mul, neg_one_mul, add_neg_cancel, le_refl, implies_true, true_implies,
      ← sub_eq_add_neg, sub_nonpos] at z
    exact sup_eq_right.mp (eq_of_le_of_rk_ge le_sup_right z).symm
  rk_le := by
    rintro _ _ c ⟨e,rfl,rfl⟩ k
    simpa using pair a h e e 1 0 c (by simpa)
  rk_ge := by
    rintro _ _ c ⟨e,rfl,rfl⟩ k
    simpa using pair a h e e (-1) 0 (-c) (by simpa)

lemma match_write (w : Word t T T.mult) :
    (bridge a h).Has (a.write w) (s.v (a:=Mat.one) w) :=
  ⟨.var w,rfl,rfl⟩

lemma read_back (w : Word t T T.mult) {x} (hx : (bridge a h).Has (a.write w) x) :
    s.v (a:=Mat.one) w = x := by
  exact le_antisymm ((bridge a h).le (match_write a h w) hx le_rfl)
    ((bridge a h).le hx (match_write a h w) le_rfl)

lemma read_sharp (b : Bright t T T.mult) {x} (hx : (bridge a h).Has (a.write b.toWord) x) :
    d.sf (s.s (a:=Mat.one) b) = x := by
  erw [← s.sv]
  exact read_back a h b.toWord hx

end Receive

open Receive

def receive (a : Atlas T L) {d : Desk t} (s : Spell (dictionary t T) d)
    (h : s.Records (edition t T) .broad) :
    a.Importer d where
  toBridge := bridge a h
  weak := by rintro _ ⟨w,rfl⟩; exact ⟨_, match_write a h w⟩
  strong := by rintro _ _ hx ⟨b,rfl⟩; exact ⟨_, read_sharp a h b hx⟩
  horiz := by
    rintro _ x hx ⟨b,rfl⟩
    refine ⟨s.h (a:=Mat.one) b, ?_⟩
    change d.sf (d.hs _) = x
    erw [← s.hs]
    exact read_sharp a h b.toBright hx
  splits := by
    rintro p n _ _ _ x y z hx hy hz ⟨u,v,w,rfl,rfl,rfl,e⟩ c
    have g := read_sharp a h u hx
    have k := read_sharp a h v hy
    have f := read_back a h w hz
    subst x y z
    refine ⟨_, _, rfl, rfl, h.split p n u v w e ⟨?_, ?_⟩⟩
    · rw [disjoint_iff]
      apply d.sf.injective
      rw [d.sf.app_inf, d.sf.app_bot]
      exact c.inf_eq_bot
    · rw [codisjoint_iff]
      apply d.sf.injective
      rw [d.sf.app_sup, d.sf.app_top]
      exact c.sup_eq_top

end Atlas

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
