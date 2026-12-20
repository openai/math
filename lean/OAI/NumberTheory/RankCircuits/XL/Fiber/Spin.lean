module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Cusps
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Label
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Shelf

/-!
# Spinning

At a fixed tame level the spin (SL at q) acts transitively on panels
of a page.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Auto.GL2

/-- The spin group (integral). -/
abbrev Reel (q : Primes) := ↥(det.ker : Subgroup (Kq q))

namespace Reel

def turn : Reel q := ⟨GL2.turn,det_turn⟩

def upper (z : ℤ_[q]) : Reel q := ⟨_,det_upper z⟩

def lower (z : ℤ_[q]) : Reel q := ⟨_,det_lower z⟩

variable (g : Reel q)

lemma det : g.1.det = 1 := g.2

end Reel

/-- Deck action, supported at q. -/
def helm : Reel q →* CX where
  toFun g := ⟨hereK q g.1,1,by rw [map_one, dpos_hereK, Reel.det]; simp⟩
  map_one' := Duo.ext (map_one _) rfl
  map_mul' _ _ := Duo.ext (map_mul (hereK q) _ _) (mul_one _).symm

variable (g : Reel q)

lemma helm_ga : (helm g).ga = hereK q g.1 := rfl
lemma helm_base : (helm g).base = 1 := rfl

lemma helm_deck {n} (d : ¬ q.val ∣ n) : helm g ∈ deck n := by
  rw [mem_deck, helm_ga, Level.hereK_mem_ga, Level.full_of_not_dvd d]
  exact ⟨trivial,rfl⟩

lemma helm_mem : helm g ∈ deck (plinth q) :=
  helm_deck g (tame_plinth q)

lemma helm_harbor : helm g ∈ harbor q :=
  Deck.in_harbor (helm_mem g)

lemma wind_helm : wind (helm g) = KA.single q g.1 := by
  apply ig_injective
  rw [Deck.ig_wind (helm_mem g),helm_ga,ig_single]

lemma Deck.wind_det {n} {a : CX} (h : a ∈ deck n) (q : Primes) :
    (wind a q).det = 1 :=
  (KA.det_apply ..).symm.trans (congrFun (Deck.det h) q)

/-- The spin translates of the canonical sail. -/
def whirl (g : Reel q) : Sail q :=
  (mast q).push (helm_harbor g)

lemma whirl_w (x) : (whirl g).w x = glow q (helm g⁻¹ • x) := by
  rw [map_inv]; rfl

lemma whirl_one : whirl 1 = mast q := by
  ext x
  rw [whirl_w,inv_one,map_one,one_smul]; rfl

lemma push_whirl (h) : (whirl h).push (helm_harbor g) = whirl (g*h) := by
  ext
  rw [Sail.push_w,whirl_w,whirl_w,mul_inv_rev,map_mul,mul_smul,map_inv _ g]

lemma whirl_action (h) (x) :
    (whirl g).w (helm h • x) = (whirl (h⁻¹*g)).w x := by
  rw [whirl_w,whirl_w,mul_inv_rev,inv_inv,map_mul,mul_smul]

namespace Page

variable (A : Page q)

lemma factor : A.M.factorization q.val = A.n := by
  simp [M,Nat.factorization_mul (NeZero.ne _) (NeZero.ne _),
    Nat.factorization_eq_zero_of_not_dvd A.tame,q.2.factorization_pow]

lemma slot : Level.full A.M q = ball q A.n := by
  rw [Level.full_apply,A.factor]

lemma factor_away {l : Primes} (ne : l ≠ q) :
    A.M.factorization l.val = A.N.factorization l.val := by
  have : l.val ≠ q.val := fun e => ne (Subtype.ext e)
  simp [M,Nat.factorization_mul (NeZero.ne _) (NeZero.ne _),
    q.2.factorization_pow,this.symm]

lemma slot_away {l : Primes} (ne : l ≠ q) :
    Level.full A.M l = Level.full A.N l := by
  rw [Level.full_apply,A.factor_away ne,Level.full_apply]

lemma wind_res {a b} (ha : a ∈ deck A.N) (hb : b ∈ deck A.N)
    (e : Kq.res q A.n (wind a q) = Kq.res q A.n (wind b q)) :
    KA.res A.M (wind a) = KA.res A.M (wind b) := by
  rw [KA.res_eq_iff]
  intro l
  by_cases h : l = q
  · rwa [h,A.factor]
  rw [A.factor_away h]
  exact (KA.res_eq_iff ..).mp
    (by rw [(Level.mem_full ..).mp (Deck.level ha), (Level.mem_full ..).mp (Deck.level hb)]) l

variable [FiberAPI]

lemma helm_agree {g h : Reel q} (e : Kq.res q A.n g.1 = Kq.res q A.n h.1)
    {x} (hx : x ∈ A.F) : helm g • x = helm h • x :=
  Deck.agree (helm_mem g) (helm_mem h)
    (A.wind_res (helm_deck g A.tame) (helm_deck h A.tame)
      (by simpa only [wind_helm,KA.single_self]))
    (A.level hx)

lemma whirling (s : Sail q) :
    ∃ g : Reel q, Like A.F s.w (whirl g).w := by
  have := A.plain.tame_panel rfl
  obtain ⟨a,d,e⟩ := A.conjugate_of s (mast q) A.N fun _ h =>
    (A.plain.same ..).mp (Subsingleton.elim ..) (A.plain.mem_F.mpr
      (by rw [A.plain_M]; exact h))
  let g : Reel q := ⟨_,Deck.wind_det (inv_mem d) q⟩
  refine ⟨g⁻¹, fun x hx => ?_⟩
  rw [e hx,slide_apply,whirl_w,inv_inv,
    Deck.agree (inv_mem d) (helm_deck g A.tame)
      (A.wind_res (inv_mem d) (helm_deck g A.tame) (by rw [wind_helm, KA.single_self]))
      (A.level hx)]
  rfl

namespace Point

variable {A}

lemma on_like {x : A.Point} {s u : Sail q}
    (e : Like A.F s.w u.w) : x.On s ↔ x.On u := by
  rw [x.on_panel,x.on_panel,(A.same ..).mpr e]

/-- Testing with only spin translates. -/
lemma all_beams {x : A.Point} (P : AV X → Prop)
    (closed : ∀ ⦃w w'⦄, Like A.F w w' → P w' → P w)
    (hor : ∀ r, A.land r = x → P r.w)
    (vert : ∀ g, x.On (whirl g) → P (whirl g).w)
    {w} (h : w ∈ beams q x.R) :
    P w := by
  rcases x.beam_cases h with ⟨r,e,rfl⟩|⟨s,i,rfl⟩
  · exact hor r e
  obtain ⟨g,l⟩ := A.whirling s
  exact closed l (vert g ((on_like l).mp i))

variable {x y : A.Point}

lemma exists_whirl (x : A.Point) : ∃ g, x.On (whirl g) := by
  obtain ⟨s,i⟩ := x.exists_on
  obtain ⟨g,l⟩ := A.whirling s
  exact ⟨g,(on_like l).mp i⟩

lemma on_rotate {g : Reel q} (s : Sends (helm g) x.R y.R)
    {h} (i : x.On (whirl h)) :
    y.On (whirl (g*h)) := by
  have k := (Deck.inverse (helm_mem g) s).pull_sail
    (inv_mem (helm_harbor g)) i
  simpa only [inv_inv,push_whirl] using k

lemma rotate (x : A.Point) :
    ∃ (g : Reel q) (y : A.Point), Sends (helm g) y.R x.R ∧ y.On (mast q) := by
  obtain ⟨g,i⟩ := x.exists_whirl
  obtain ⟨y,s⟩ := Deck.sends_some (helm_mem g⁻¹) x
  exact ⟨g,y,by simpa using Deck.inverse (helm_mem g⁻¹) s,
    by simpa only [inv_mul_cancel, whirl_one] using on_rotate s i⟩

end Point
end Page

lemma Reel.induct (P : Reel q → Prop) (u : ∀ a, P (Reel.upper a))
    (l : ∀ a, P (Reel.lower a))
    (mul : ∀ ⦃g h⦄, P g → P h → P (g*h)) (g) : P g := by
  obtain ⟨a,b,c,d,e⟩ := factor_SL _ (Reel.det g)
  rw [show g = Reel.lower a * (Reel.upper b * Reel.lower c * Reel.upper d)
    from Subtype.ext e]
  exact mul (l _) (mul (mul (u _) (l _)) (u _))

end OAI.NumberTheory.RankCircuits.XL.Fiber
