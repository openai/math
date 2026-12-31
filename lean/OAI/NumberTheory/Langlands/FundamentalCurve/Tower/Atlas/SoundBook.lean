module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.ArcBuilder
public import OAI.NumberTheory.Langlands.FundamentalCurve.PageRead
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# The key formulas through specialization
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

namespace Atlas
variable {A : T.Atlas} [A.Valid] {w u : NNReal}
open Ledger WireSys


/-- All pages render and travel upon specialty. -/
structure SoundBook (a : Profile T.K → (A.ledger y).Page)
    {P : RawPP B.R.N} (σ : ∀ {X}, (T.prod J).pred X → P.pred X) : Prop where
  renders (f) : (a f).Renders f.mass σ
  travels (f q) : (a f).Travels f.mass σ q

namespace SoundBook

variable {a : Profile T.K → (A.ledger y).Page} {i : J}

theorem of_clear (ha : Book i a) (clear : ∀ f, (a f).Clear f.mass)
    {p : WinRead (T.prod J)} (l : p.Lights (T.const y)) :
    SoundBook a p.sp where
  renders f := (clear f).renders (ha.holds f) l
  travels f q := (clear f).travels (ha.travels f q) l

theorem same {p p' : WinRead (T.prod J)} (h : SoundBook a p.sp)
    (s : p.Same p') : SoundBook a p'.sp := by
  have transfer {X} (v v' : PPTrial (T.prod J).pred ℝ X)
      (he : p.trial v id id = p.trial v' id id) :
      p'.trial v id id = p'.trial v' id id := by
    rw [← dist_eq_zero, ← s.dist_trial, he, dist_self]
  constructor
  · intro f w hw X x k hx hk
    exact transfer (.cut ((a f).jet w x))
      (.sup (.cut ((A.ledger y).sections w x)) (.cut ((a f).den w X)))
      (h.renders f hw hx hk)
  · intro f q w u hw hu X x
    exact transfer (.pre (X ◁ₐ (A.ledger y).rad q w u) (.cut ((a f).jet u x)))
      (.cut ((a f).jet w x)) (h.travels f q hw hu x)

theorem tangent {p : ℝ → WinRead (T.prod J)} {r}
    (t : WinRead.Tangent p (T.const y) r)
    (h : ∀ d, SoundBook a (p d).sp) :
    SoundBook a r where
  renders f := by
    intro w hw X x k hx hk
    exact t.term_eq (.var ((a f).jet w x))
      (.sup (.var ((A.ledger y).sections w x)) (.var ((a f).den w X))) id
      (Eventually.of_forall fun d => (h d).renders f hw hx hk)
  travels f q := by
    intro w u hw hu X x
    exact t.term_eq (.pre (X ◁ₐ (A.ledger y).rad q w u) (.var ((a f).jet u x)))
      (.var ((a f).jet w x)) id (Eventually.of_forall fun d => (h d).travels f q hw hu x)

variable {P : RankPP B.R.N ℝ} (σ : Obs (T.prod J).toRankPP P)
    (ha : Book i a) (h : SoundBook a σ.sp)
    {f g : Profile T.K} (hfg : f ≤ g) (hg : g.mass ≤ w)

include h ha hfg hg

theorem restrict (x : (T.prod J).pred X) :
    σ.sp ((a g).jet w x) ⊔ σ.sp ((a f).den w X) = σ.sp ((a f).jet w x) := by
  let q : Nat.Primes := ⟨2,Nat.prime_two⟩
  have hf := (Profile.mass_le_mass hfg).trans hg
  refine (Page.cross_den σ σ (ha.holds g) (ha.holds f) (h.renders _) (h.renders _)
    (h.travels g q) (h.travels f q) (fun _ _ => rfl) ?_ hg hf x).symm
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop w] with u hu
  apply σ.mono
  rw [← (ha.holds g).bot (hg.trans hu), ← (ha.holds f).bot (hf.trans hu)]
  exact le_sup_left.trans (ha.restrict hfg (hg.trans hu) _).le

theorem grade (x : (T.prod J).pred X) :
    σ.sp ((a g).jet w x ⊓ (a f).den w X) =
      σ.sp ((a g).jet w x) ⊓ σ.sp ((a f).den w X) := by
  apply eq_of_le_of_rk_ge (σ.sp_inf_le ..)
  have s := Ranked.rk_sup_add_rk_inf ((a g).jet w x) ((a f).den w X)
  have t := Ranked.rk_sup_add_rk_inf (σ.sp ((a g).jet w x)) (σ.sp ((a f).den w X))
  rw [ha.restrict hfg hg] at s
  have len {X} (z : (T.prod J).pred X) : rk (σ.sp z) = σ.scale * rk z := σ.len z
  rw [h.restrict σ ha hfg hg, len, len, len] at t
  rw [len]
  linarith only [t, congrArg (σ.scale * ·) s]

end SoundBook
end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
