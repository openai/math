module

public import OAI.NumberTheory.RankCircuits.Assembly.Layout
public import OAI.NumberTheory.RankCircuits.Window.Cell.Reward

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology
open Window MeasureTheory

structure Tile (P : Palette) (a : ℝ) where
  i : Fin (P.n + 1)
  ok :
    let r := i.val * P.period - P.wrap a
    max r 0 < min (r + P.period) width

namespace Tile

variable {P : Palette} {a : ℝ}

theorem inj : Function.Injective (i (P:=P) (a:=a)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ h
  cases h
  rfl

instance : Fintype (Tile P a) := Fintype.ofInjective i inj

theorem card : Fintype.card (Tile P a) ≤ P.n + 1 := by
  simpa using Fintype.card_le_of_injective (@i P a) inj

variable (t : Tile P a)

def base := t.i.val * P.period - P.wrap a
def lo := max t.base 0
def hi := min (t.base + P.period) width
def start := t.lo - t.base
def tile := Set.Ioc t.lo t.hi

theorem len : 0 < t.hi-t.lo ∧ t.hi-t.lo ≤ P.period := by
  have h : t.lo < t.hi := t.ok
  constructor <;> cash unfold [lo,hi]

theorem start_mem : 0 ≤ t.start ∧ t.start ≤ width := by
  constructor <;> cash [t.len, P.period_le] unfold [start,lo,hi]

theorem mem {x} (h : x ∈ t.tile) : x ∈ band ∧ P.wrap (x + a) = x - t.base := by
  change t.lo < x ∧ x ≤ t.hi at h
  refine ⟨⟨by cash unfold [lo], by cash unfold [hi]⟩, ?_⟩
  obtain ⟨-,z,hz⟩ := (toIocMod_eq_iff P.period_pos).mp
    (show toIocMod P.period_pos 0 a = P.wrap a from rfl)
  apply (toIocMod_eq_iff P.period_pos).mpr
  refine ⟨⟨by cash unfold [lo], by cash unfold [hi]⟩, z + t.i.val, ?_⟩
  rw [zsmul_eq_mul] at hz ⊢
  push_cast
  cash unfold [base]

theorem separate (u : Tile P a) {x} (ht : x ∈ t.tile) (hu : x ∈ u.tile) : t = u := by
  apply inj
  apply Fin.ext
  cash [(t.mem ht).2,(u.mem hu).2,P.period_pos] unfold [base] over ℝ

theorem nper (P : Palette) : P.n * P.period = width := by
  cash [P.n_real] unfold [Palette.period]

theorem cover (P : Palette) (a : ℝ) {x} (hx : x ∈ band) : ∃ t : Tile P a, x ∈ t.tile := by
  change 0 < x ∧ x ≤ width at hx
  have ha : 0 < P.wrap a ∧ P.wrap a ≤ P.period := P.wrap_mem a
  have hp := P.period_pos
  let n := ⌈(x + P.wrap a)/P.period⌉₊ - 1
  have h₀ : n * P.period < x + P.wrap a := by cash
  have h₁ : x + P.wrap a ≤ (n+1:ℝ)*P.period := by cash
  let i : Fin (P.n+1) := ⟨n,by cash -zeta [nper P] over ℝ⟩
  have h₂ : max (i.val*P.period-P.wrap a) 0 < x := by simpa [i,sub_lt_iff_lt_add] using And.intro h₀ hx.1
  have h₃ : x ≤ min (i.val*P.period-P.wrap a+P.period) width := by simp [i]; constructor <;> cash -zeta
  exact ⟨⟨i,h₂.trans_le h₃⟩,h₂,h₃⟩

end Tile

structure Scene where
  X : ℝ
  big : 1 ≤ X
  P : Palette
  cap : P.cap ≤ 4*X^4
  count : P.n ≤ exp (2*X)

theorem exp_two {t : ℝ} (ht : t ≤ width) : exp t ≤ 2 := by
  rw [← le_log_iff_exp_le (by norm_num)]
  cash [one_sub_inv_le_log_of_pos (x:=2) (by norm_num)] unfold [width]

structure Cell where
  x : ℝ
  a : Style
  m : ℝ
  pos : 0 < m
  σ : ℝ
  sign : σ = 1 ∨ σ = -1

namespace Cell

variable (C : Cell)

def echo (e : Return) : Cell where
  x := C.x - e.gap
  a := C.a
  m := C.m * exp (-e.gap/2)
  pos := mul_pos C.pos (exp_pos _)
  σ := e.ζ * C.σ
  sign := by rcases C.sign with h|h <;> rcases e.sign with k|k <;> simp [h,k]

def box (t : ℝ) := Set.Ioc (t+C.x) (t+C.x+width)

variable (S : Scene)

abbrev Tiles := Tile S.P C.a.1

def strip (t : ℝ) (u : C.Tiles S) : Strip where
  x := t + C.x + u.lo
  ℓ := u.hi - u.lo
  m := C.m * (exp (-u.start) / S.P.norm)
  C := exp (u.start/2) * S.P.c C.a.2
  b := bank S.X * exp (u.start/2)
  σ := C.σ
  pos := u.len.1
  short := u.len.2.trans S.P.period_le
  weight := mul_pos C.pos (div_pos (exp_pos _) S.P.norm_pos)
  clip := mul_pos (exp_pos _) (S.P.mem _).1
  bank := by
    have h := one_le_exp (show 0 ≤ u.start/2 by cash [u.start_mem])
    cash [one_le_pow₀ (n:=4) S.big,(S.P.mem C.a.2).2,S.cap] unfold [Window.bank]
  sign := C.sign

variable (t : ℝ) (u : C.Tiles S)

theorem strip_echo (e : Return) :
    e.Pair (C.strip S t u) ((C.echo e).strip S t u) where
  x := by simp [strip,echo]; cash
  ℓ := rfl
  m := by simp [strip,echo]; cash
  C := rfl
  b := rfl
  σ := rfl

theorem strip_band (x) : x ∈ (C.strip S t u).band ↔ x-(t+C.x) ∈ u.tile := by
  simp [Strip.band,strip,Tile.tile]
  constructor <;> intro h <;> constructor <;> cash

theorem strip_sub : (C.strip S t u).band ⊆ C.box t := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := (u.mem ((C.strip_band ..).mp hx)).1
  constructor <;> cash

theorem strip_sep (v : C.Tiles S) {x}
    (hu : x ∈ (C.strip S t u).band) (hv : x ∈ (C.strip S t v).band) : u = v :=
  u.separate _ ((C.strip_band ..).mp hu) ((C.strip_band ..).mp hv)

theorem strip_cover {x} (hx : x ∈ C.box t) :
    ∃ w, x ∈ (C.strip S t w).band := by
  obtain ⟨h₁,h₂⟩ := hx
  obtain ⟨w,hw⟩ := Tile.cover S.P C.a.1 (x:=x-(t+C.x)) (by constructor <;> cash)
  exact ⟨w,(C.strip_band ..).mpr hw⟩

theorem profiles {x} (hx : x ∈ (C.strip S t u).band) :
    let a := S.P.atStyle (x-(t+C.x)) C.a
    (C.strip S t u).f x = C.m * S.P.f a.1 ∧
    (C.strip S t u).bankAt x = S.P.b S.X a ∧
    (C.strip S t u).clipAt x = S.P.C a := by
  have he : S.P.wrap (x-(t+C.x)+C.a.1) = u.start + (x - (t+C.x+u.lo)) := by
    rw [(u.mem ((C.strip_band ..).mp hx)).2]
    cash unfold [Tile.start]
  simp only [Strip.f,Strip.bankAt,Strip.clipAt,strip,Palette.f,Palette.b,
    Palette.C,Palette.z,Palette.atStyle,Palette.wrap_wrap]
  rw [he,neg_add,neg_sub,add_div,exp_add,exp_add]
  exact ⟨by cash,by cash,by cash⟩

theorem strip_amp :
    (C.strip S t u).m ≤ C.m * 2 := by
  have h : exp (-u.start) ≤ 1 := exp_le_one_iff.mpr (by cash [u.start_mem])
  change C.m * (exp (-u.start) / S.P.norm) ≤ _
  cash [C.pos,S.P.norm_ge]

theorem strip_bank : (C.strip S t u).b ≤ bank S.X * 2 :=
  mul_le_mul_of_nonneg_left (exp_two (by cash [u.start_mem])) (bank_nonneg _)

theorem strip_C : S.P.c C.a.2 ≤ (C.strip S t u).C :=
  le_mul_of_one_le_left (S.P.mem _).1.le (one_le_exp (by cash [u.start_mem]))

theorem strip_short : (C.strip S t u).ℓ ≤ S.P.period := u.len.2

theorem strip_ends :
    t + C.x ≤ (C.strip S t u).x ∧
    (C.strip S t u).x + (C.strip S t u).ℓ ≤ t + C.x + width := by
  simp only [strip,Tile.lo,Tile.hi]
  constructor <;> cash
