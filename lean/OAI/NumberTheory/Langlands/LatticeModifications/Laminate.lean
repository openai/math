module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Band
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Pad
public import OAI.NumberTheory.Langlands.LatticeModifications.Length
import OAI.NumberTheory.Langlands.Fr.RibbonMelt

/-!
# Fitting a spotlight in lacquered brackets

Take a spotlight and a lacquer margin covering all test paths. Add one
extra tag to this margin on each band (and include one off-band also,
to keep shallow thickness). The resulting brackets also cover
the expanded cell of the spotlight. Take a fine environment holding
these brackets through all relevant durations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Matrix Fr Digit Period Filter Traj

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Frame-path brackets in an arbitrarily wide environment. -/
lemma Traj.Env.exists_finer_of_gap (F : Env p ι) (hF : F.Ok)
    {x y : ℝ → Fr p ι} {T : ℝ} (h : SubTo T y x)
    (hx : StepOn x (slit p)) (hy : StepOn y (slit p)) :
    ∃ E : Env p ι, E.Finer F ∧ Fr.Bounds E.g E.b x T ∧ Fr.Bounds E.g E.b y T := by
  obtain ⟨n,bx⟩ := (eventually_bounds F.g hx T).exists
  obtain ⟨m,by'⟩ := (eventually_bounds F.b hy T).exists
  have hi := le_lat_uniform_pow F.g n
  have lo := lat_uniform_pow F.b m
  have le := lo.trans (le_trans hF hi)
  exact ⟨⟨F.Λ,(uniform p ι ^ n)⁻¹ * F.g,uniform p ι ^ m * F.b⟩,⟨rfl,hi,lo⟩,
    ⟨hx,le,by'.lower.trans h,bx.upper⟩,⟨hy,le,by'.lower,h.trans bx.upper⟩⟩

namespace FieldSetup

lemma Lacquer.env [ShellBaseAPI] {a : ℝ → (FrameC p)ˣ} {n}
    (ha : Lacquer a n) {K L} {T : Traj p ι} (hs : T.Sane) (hb : T.Bounded K)
    (hl : K * (p : ℝ)^n ≤ L) (D : ℝ) :
    ∃ E : Env p ι, E.Λ = T.Λ ∧ E.Bracket L (hi a T.M) (lo a T.M) ∧
        Fr.Bounds E.g E.b (hi a T.M) D ∧ Fr.Bounds E.g E.b (lo a T.M) D ∧
        Fr.rate E.g (lo a T.M) - E.base = n * Fintype.card ι * logP p := by
  obtain ⟨g,b,d,hd,hlo,hhi,hg,hb⟩ := ha.bound hb
  have hp := ha.padded (d := D) T.M
  obtain ⟨E,he,lo,hi⟩ := Env.exists_finer_of_gap ⟨T.Λ,g,b⟩ hlo.le
    (hp.low.trans hp.high) hhi.step hlo.step
  refine ⟨E,he.eq,⟨_,he,⟨hg.mono hl,hb.mono hl⟩,d,hd,hhi,hlo⟩,lo,hi,?_⟩
  have e := E.rate_eq (T := T) he.eq
  rw [hs.mean, ShellBaseAPI.rate] at e
  rw [ShellBaseAPI.rate,ha.lo_height hs.step]
  linarith

end FieldSetup

namespace Pin
open FieldSetup

local notation "sc" => GeneralLinearGroup.scalar

private lemma paid {c : Cell p ι} (h : c.Fit) :
    deck (sc ι c.factor * c.frame) ≤ deck c.lower := by
  rw [deck_le]
  intro i
  have e : (sc ι c.factor * c.frame).val.col i = c.factor.val • c.frame.val.col i := by
    rw [Units.val_mul]
    change (Matrix.scalar ι c.factor.val * c.frame.val).col i = _
    ext j
    simp
  rw [e]
  have g := col_mem_deck c.lower i
  rw [Cell.col_lower] at g
  split at g
  · exact g
  · rw [one_smul] at g
    obtain ⟨_,e⟩ := h.integral
    rw [← e, algebraMap_smul]
    exact (deck c.lower).smul_mem _ g

lemma Stage.Spot.set {x : Stage p ι} {a b : (FrameC p)ˣ} {f} (h : x.Spot a f) {d} (hb : IsInt d b.val) :
    x.Set (sc ι (a*b)⁻¹ * f) (sc ι (a*b) * f) d := by
  have g : SubAt d (sc ι (a*b) * x.cell.frame) x.cell.lower := by
    rw [mul_comm, map_mul, mul_assoc, ← h.factor]
    exact (duo_self hb _).1.trans (subAt_of_deck_le (paid h.fit) _)
  refine ⟨h.fit,h.pivot,h.axis,h.ne,?_,?_⟩
  · rw [map_inv]
    simpa only [inv_mul_cancel_left] using (g.trans (subAt_of_deck_le h.bot _)).left (sc ι (a*b))⁻¹
  · exact ((subAt_of_deck_le h.top _).left _).trans g


variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {l : S.Scope p} {q : l.Quake} {w : S.Reading}
    {X : q.Loupe w} {s : Bool} {t : S.clock.Color}
    {J : Pin} {m : Micro} {u : ℝ}
    {z : S.clock.Osc → ℝ} {gap : ℝ} {i : S.clock.Osc} {j : ℝ}
    {good : q.Pair → ℝ → Prop → Prop}

local notation "T" => (fun y ↦ play y s t i.fst j)
local notation "dims" => Fintype.card (S.Idx (S.clock.reads i.fst))

lemma Spotlight.offer [ShellBaseAPI] [Casting]
    (P : Spotlight X.center s t i.1 j J good)
    (op : J.Open) (short : J.hi ≤ J.lo * p) (le : J.cap ≤ Rates.span m u)
    {a : ℝ → (FrameC p)ˣ} {n} (ha : Lacquer a n)
    (sane : ∀ y : q.Pair, (T y).Sane)
    {K} (hb : (T X.center).Bounded K)
    (hl : K * (p : ℝ)^(1+n) ≤ m.coarse)
    (hh : ((1+n : ℕ) : ℝ) * dims * logP p ≤ m.lg ^ 100)
    (h : ∀ d ∈ seats z gap, Pitched p d →
      ∀ y ∈ X.shell d, y.label = X.center.label →
        good y (d i) (Target X y d) ∧
        (T X.center).Λ = (T y).Λ ∧
        Padded (Rates.span m u) a (T X.center).M (T y).M) :
    Nonempty (Offer X s t m u z gap i j J) := by
  let b := fun v => Coil.ft p (J.shift p v) (q.tag i.1).z
  have lb : Lacquer b 1 :=
    ⟨(J.step_shift p).map (fun k => Coil.ft p k _),
      fun _ _ => (Shellac.tag _).twist _⟩
  obtain ⟨E,he,hb,lo,hi,height⟩ :=
    (lb.mul ha).env (sane _) hb hl (Rates.span m u)
  have pad := (lb.mul ha).padded (d := Rates.span m u) (T X.center).M
  let A : Cast p (S.Idx (S.clock.reads i.1)) J m u :=
    ⟨op,short,le,E,_,_,P.stage,P.step,hb,lo,hi,pad.low.trans pad.high,height.le.trans hh,
      by
        intro v k hv hk
        obtain rfl := (hk.shift op short).symm
        exact (P.spot hv hk).set ((ha.ok v hv).whole _)⟩
  apply Casting.offer (A := A)
  intro d hd hp y hy hy'
  obtain ⟨g,e,r⟩ := h d hd hp y hy hy'
  have gap := (lb.padded _).trans r
  exact ⟨T y,.refl _ _,
      ⟨he.trans e, (sane y).step,hi.le,hi.lower.trans gap.low,gap.high.trans lo.upper⟩,
      gap.high,gap.low,fun _ hv _ hk => P.turn hv hk g hy'⟩

end Pin
end OAI.NumberTheory.Langlands.LatticeModifications
