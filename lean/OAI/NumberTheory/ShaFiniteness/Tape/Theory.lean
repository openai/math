module

public import OAI.NumberTheory.ShaFiniteness.Tape.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness
open Filter Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits
variable {D : Script}

namespace Tape

variable {S : Square D} (t : Tape S)

structure Color (q : Nat.Primes) (w : ℝ) (m : ℕ) where
  proj : Fin m → (t.Reg ⟶ₒ t.Reg)
  ortho (i j) : proj i * proj j = if i = j then proj i else 0
  sum : ∑ i, proj i = 1
  rank (i) : len (proj i).range = 1 / (m : ℝ)
  cheap (i) {X} : t.Cheap X → (proj i).map X ≤ X
  commute (i) {f : D.R} : f.Good D.n → f.cost D.n ≤ 0 →
    t.act f * proj i = proj i * t.act f
  shift (i j) : j.val = (i.val + 1) % m →
    t.act (D.pow q w) * proj i = proj j * t.act (D.pow q w)
  speed {f : D.R} {k : ℕ} : f.Good D.n → f.cost D.n ≤ k * w → ∀ i j : Fin m,
    (∀ a : ℕ, a ≤ k → j.val ≠ (i.val + a) % m) → proj j * t.act f * proj i = 0

class Colors : Prop where
  exists_color (q : Nat.Primes) {w : ℝ} {m : ℕ} : 0 < w → 0 < m → Nonempty (t.Color q w m)

/-- The register: built as an ultraproduct. Ordinary convergence suffices in its API. -/
class Register : Prop where
  total_cut : total t.Cut = 1
  act_one : t.act 1 = 1
  act_add {f g : D.R} : f.Rat D.n → g.Rat D.n → t.act (f + g) = t.act f + t.act g
  act_mul {f g : D.R} : f.Rat D.n → g.Rat D.n → t.act (f * g) = t.act f * t.act g
  len_act_range {f : D.R} : f.Rat D.n → f.Pure → len (t.act f).range = f.rank
  take_bot : t.take ⊥ = ⊥
  take_top : t.take ⊤ = ⊤
  take_inf (X Y) : t.take (X ⊓ Y) = t.take X ⊓ t.take Y
  take_sup (X Y) : t.take (X ⊔ Y) = t.take X ⊔ t.take Y
  len_take (X : S.LongSeq) {r : ℝ} :
    Tendsto (fun n => len (X n) / (n + 1 : ℝ)) atTop (𝓝 r) → len (t.take X) = r
  take_act {f : D.R} (hf : f.Rat D.n) (X : S.LongSeq) :
    t.take (fun n => ((S.slot _).vert f).map (X n)) = (t.act f).map (t.take X)

/-- Modules of sections; generic cuts and their saturation. -/
class Saturation : Prop where
  generic_inf (T U) : t.generic (T ⊓ U) = t.generic T ⊓ t.generic U
  generic_sup (T U) : t.generic (T ⊔ U) = t.generic T ⊔ t.generic U
  len_le_generic {T} (hT : S.Module T) {w : ℝ} (hw : 0 ≤ w) :
    len (T w) ≤ w * len (t.generic T)
  tendsto_generic {T} (hT : S.Module T) :
    Tendsto (fun w => len (T w) / w) atTop (𝓝 (len (t.generic T)))
  module_sat (X) : S.Module (t.sat X)
  deg_sat (X w) : (S.V w).deg (t.sat X w) = 0
  sat_inf (X Y) : t.sat (X ⊓ Y) = t.sat X ⊓ t.sat Y
  generic_sat_le (X) : t.generic (t.sat X) ≤ X
  generic_sat {X} (hX : t.Small X) : t.generic (t.sat X) = X
  le_sat {X} {T} (hT : S.Module T) (hneut : ∀ w, (S.V w).deg (T w) = 0)
      (hle : t.generic T ≤ X) : T ≤ t.sat X
  le_sat_of_small {X} {T} (hT : S.Module T) (hX : t.Small X) (hle : t.generic T ≤ X) :
    T ≤ t.sat X
  sat_act {f : D.R} (hf : f.Good D.n) {w w'} (hw : w + f.cost D.n ≤ w') (Y) :
    t.sat ((t.act f).comap Y) w = (S.send f w w').comap (t.sat Y w')
  comap_sat_scalar {f : D.R} (hf : f.Good D.n) (hsc : f.Scalar) (hne : f ≠ 0)
      {w w'} (hw : w + f.cost D.n ≤ w') (Y) :
    (S.send f w w').comap (t.sat Y w') = t.sat Y w
  stable_scalar {f : D.R} (hf : f.Rat D.n) (hsc : f.Scalar) {X} (hX : t.Adm X) :
    t.Stable f X
  generic_map_le {f : D.R} (hf : f.Good D.n) {T U} (hT : S.Module T) {c}
      (hc : f.cost D.n ≤ c)
      (h : ∀ w, (S.send f w (w+c)).map (T w) ≤ U (w+c)) :
    (t.act f).map (t.generic T) ≤ t.generic U

class Generation : Prop where
  module_gen (T s) : S.Module (S.gen T s)
  gen_le {T} (hT : S.Module T) (s) : S.gen T s ≤ T
  gen_self {T} (hT : S.Module T) (s) : S.gen T s s = T s
  len_gen {T} (hT : S.Module T) (hpr : S.PrefixClosed T) {s w : ℝ} (hs : s ≤ w) :
    len (S.gen T s w) = len (T s) + (w - s) * len (t.span T s)
  len_support {T} (hT : S.Module T) (hpr : S.PrefixClosed T) (s w : ℝ) :
    len (T s) + (w - s) * len (t.span T s) ≤ len (T w)
  span_mono {T} (hT : S.Module T) : Monotone (t.span T)
  /-- Cover generators by a consecutive-block grid with two powers. -/
  gen_cover {T} (hT : S.Module T) {q r : Nat.Primes} (hqr : q ≠ r)
      {s w δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) (hw : w = s + (n+1 : ℝ) * δ) :
    S.gen T s w ≤ ⨆ i : Fin (n+1),
      (S.send (D.pow q (i.val * δ) * D.pow r ((n - (i.val : ℝ)) * δ)) (s+δ) w).map (T (s+δ))

/-- The digit of a vertical cut, viewed as horizontal. -/
class Digits : Prop where
  digit_self (q d) : t.digit q d d = (S.V d).obj.id
  digit_ker (q) {d} (hd : 0 ≤ d) (w) :
    (t.digit q d w).ker = (S.send (D.pow q d) (w-d) w).range
  digit_prefix (q d) {w w'} (hw : w ≤ w') :
    (t.digit q d w').comp (S.send 1 w w') = t.digit q d w
  digit_integral (q d w) :
    (S.V w).Fee (S.V d) (t.digit q d w) 0
  digAct_integral (q d) {f : D.R} (hf : f.Good D.n) :
    (S.V d).Fee (S.V d) (t.digAct q d f) 0
  digit_act (q d) {f : D.R} (hf : f.Good D.n) {w w'} (hw : w + f.cost D.n ≤ w') :
    (t.digit q d w').comp (S.send f w w') =
      (t.digAct q d f).comp (t.digit q d w)
  read_sat (q d) {X} (hX : t.Small X) :
    t.read q d X = ⨆ w, (t.digit q d w).map (t.sat X w)
  len_read (q) {d} (hd : 0 ≤ d) {X} (hX : t.Adm X) :
    len (t.read q d X) = d * len X
  deg_read (q d) {X} (hX : t.Adm X) :
    (S.V d).deg (t.read q d X) = 0
  read_mono (q d) {X Y} (hX : t.Adm X) (hY : t.Adm Y) (h : X ≤ Y) :
    t.read q d X ≤ t.read q d Y
  read_map (q d) {f : D.R} (hf : f.Good D.n) {X Y}
      (hX : t.Adm X) (hY : t.Adm Y) (h : (t.act f).map X ≤ Y) :
    (t.digAct q d f).map (t.read q d X) ≤ t.read q d Y
  len_digAct_map_read_crt {X} (hX : t.Small X)
      {p} {v : FinEmb D.K p} {d : ℝ} (hd : 0 ≤ d)
      {f : D.R} (hf : f.Good D.n) (hsc : f.Scalar)
      (h : (1-f).DivAt D.n v d)
      (he : ∀ w : FinEmb D.K p, VPlace.mk w ≠ VPlace.mk v → f.DivAt D.n w d) :
    len ((t.digAct p d f).map (t.read p d X)) = (VPlace.mk v).weight * d * len X
  read_cheap (q d) {X} (hX : t.Cheap X) : t.read q d X = t.sat X d
  /-- Digit rebate, used to bound losses summed over rational primes. -/
  read_rebate (s : Finset Nat.Primes) {f : D.R} (hf : f.Good D.n) {X Y}
      (hX : t.Small X) (hY : t.Small Y) (d : Nat.Primes → ℝ) :
    let I := (t.act f).map X ⊔ Y
    (∑ q ∈ s, gap (t.read q (d q) I)
        ((t.digAct q (d q) f).map (t.read q (d q) X) ⊔ t.read q (d q) Y))
      ≤ t.ht X + t.ht Y + f.cost D.n

/-- Local vertical reductions on full modules. -/
class Vertical : Prop where
  vert_rank (v) : (t.vert v).rank = 1
  rank_red (v) {X} (hX : t.Adm X) : (t.red v X).rank = len X
  red_mono (v) {X Y} (hX : t.Adm X) (hY : t.Adm Y) (h : X ≤ Y) :
    t.red v X ≤ t.red v Y
  /-- Reduction is exact on sums of cheap cuts even before passing to the full module. -/
  red_cheap (v) {X Y} (hX : t.Cheap X) (hY : t.Cheap Y) :
    let L : (t.vert v).Lat := 0
    L.sg ⊓ (t.red v (X ⊔ Y)).sg =
      L.sg ⊓ (t.red v X).sg ⊔ L.sg ⊓ (t.red v Y).sg

/-- Sections for constraints. -/
class Solutions : Prop where
  sol_nil : t.sol [] = ⊤
  deg_sol (B w) : (S.V w).deg (t.sol B w) = 0
  module_sol (B) : S.Module (t.sol B)
  prefixClosed_sol (B) : S.PrefixClosed (t.sol B)
  sol_act {f : D.R} (hf : f.Good D.n) {B : t.Hist} (hB : B.On (t.Stable f))
      {w w'} (hw : w + f.cost D.n ≤ w') :
    (S.send f w w').map (t.sol B w) ≤ t.sol B w'
  sol_gate (g : Gate) (B : t.Hist) (w) :
    t.sol (B.instCut (t.act (Op.gate g)).map) w =
      (S.send (Op.gate g) w w).map (t.sol B w)
  comap_sol_block {q} {B : t.Hist} (hq : B.At (fun v => v.1 ≠ q)) {d w w'}
      (hd : 0 ≤ d) (hw : w + d ≤ w') :
    (S.send (D.pow q d) w w').comap (t.sol B w') = t.sol B w
  sol_anti (m B) : t.sol (m :: B) ≤ t.sol B
  sol_cons {m : Move D.K t.Cut} (h : t.Small m.X) (B) :
    t.sec B m.X ≤ t.sol (m :: B)
  sol_shift (m : Move D.K t.Cut) (B) {f : D.R} (hf : f.Good D.n) (hsc : f.Scalar)
      (hdiv : f.DivAt D.n m.v.2.rep m.d) {w w'} (hw : w + f.cost D.n ≤ w') :
    (S.send f w w').map (t.sol B w) ≤ t.sol (m :: B) w'

/-- Section profile inequalities, vertical degree. -/
class Profiles : Prop where
  len_sec_le (B) {X} (hX : t.Small X) {a b} (hab : a ≤ b) :
    len (t.sec B X b) ≤ len (t.sec B X a) + (b - a) * len X
  sec_growth (B) {X} (hX : t.Small X) :
    Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X))
  cheap_top : t.Cheap ⊤
  cheap_bot : t.Cheap ⊥
  small_map {f : D.R} (hf : f.Good D.n) {X} (hX : t.Small X) :
    t.Small ((t.act f).map X)
  small_comap {f : D.R} (hf : f.Good D.n) {Y} (hY : t.Small Y) :
    t.Small ((t.act f).comap Y)
  /-- Modified grade inequality for an operator on a pair of cuts. -/
  deg_grade {f : D.R} (hf : f.Good D.n) {B : t.Hist} (hB : B.On (t.Stable f))
      {X Y} (hX : t.Small X) (hY : t.Small Y) :
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    t.deg B X + t.deg B Y ≤ t.deg B K + t.deg B I + f.cost D.n * (len I - len Y)

/-- Harder-Narasimhan problem and stability. -/
class HN : Prop where
  delay_good (B) : (t.delay B).Good
  opt_span (B s) : t.Opt B s (t.span (t.sol B) s)
  sp_hn {B : t.Hist} (hB : B.On t.Sp) (s) : t.Sp (t.hn B s)
  stable_hn {f : D.R} (hf : f.Good D.n) (hz : f.cost D.n ≤ 0)
      {B : t.Hist} (hB : B.On (t.Stable f)) (s) :
    t.Stable f (t.hn B s)
  /-- Uniform continuity for approximating the cuts in a history. -/
  close_history {B : t.Hist} (hB : B.On t.Adm) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f : t.Cut → t.Cut,
      B.On (fun X => t.Adm (f X) ∧ dist (f X) X < δ) →
        (∀ w, dist (t.sol (B.instCut f) w) (t.sol B w) < ε) ∧
        (∀ X, |t.deg (B.instCut f) X - t.deg B X| < ε)

/-- Core results on vertical arithmetic for a square. -/
class Valid : Prop extends Register t, Saturation t, Generation t, Digits t, Vertical t,
  Solutions t, Profiles t, HN t, Colors t

export Colors (exists_color)
export Register (total_cut act_one act_add act_mul len_act_range take_bot take_top take_inf
  take_sup len_take take_act)
export Saturation (generic_inf generic_sup len_le_generic tendsto_generic module_sat deg_sat
  sat_inf generic_sat_le generic_sat le_sat le_sat_of_small sat_act comap_sat_scalar stable_scalar
  generic_map_le)
export Generation (module_gen gen_le gen_self len_gen len_support span_mono gen_cover)
export Digits (digit_self digit_ker digit_prefix digit_integral digAct_integral digit_act read_sat
  len_read deg_read read_mono read_map len_digAct_map_read_crt read_cheap read_rebate)
export Vertical (vert_rank rank_red red_mono red_cheap)
export Solutions (sol_nil deg_sol module_sol prefixClosed_sol sol_act sol_gate comap_sol_block
  sol_anti sol_cons sol_shift)
export Profiles (len_sec_le sec_growth cheap_top cheap_bot small_map small_comap deg_grade)
export HN (delay_good opt_span sp_hn stable_hn close_history)

end Tape

/-- Availability of the vertical arithmetic, for every square. -/
class TapeTheory : Prop where
  exists_valid {D : Script} (S : Square D) : ∃ t : Tape S, t.Valid

namespace Square

variable [TapeTheory] (S : Square D)

def tape := (TapeTheory.exists_valid S).choose

instance : S.tape.Valid := (TapeTheory.exists_valid S).choose_spec

end Square
end OAI.NumberTheory.ShaFiniteness
