module

public import OAI.NumberTheory.Langlands.GenericAssembly
public import OAI.NumberTheory.Langlands.Comb
public import OAI.NumberTheory.Langlands.Panel.Session.SessionBoard
import OAI.NumberTheory.Langlands.Panel.Session.SessionBasic
import OAI.NumberTheory.Langlands.Grading.GradeMono
import OAI.NumberTheory.Langlands.RelA.Rank

/-! Staging reassembly and combing. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Panel

/-- A target layout and a list of source packets of edges. -/
structure Campaign {C : Ac.{0}} [Abel C] (X : C) where
  Lo : Type
  Hi : Type
  ListIdx : Type
  [fl : Fintype Lo]
  [ord : LinearOrder Lo]
  [fh : Fintype Hi]
  [fj : Fintype ListIdx]
  target : Layout X Lo
  source : ListIdx → Layout X (Lo × Hi)
  fee : ℝ

namespace Campaign
attribute [instance] fl ord fh fj
variable {C D : Ac.{0}} [Abel C] [Measured C] {X : C} (c : Campaign X)

abbrev Edge := c.Lo × c.Hi
abbrev high (j : c.ListIdx) : Layout X c.Hi := (c.source j).map Prod.snd

def tax : ℝ := (Fintype.card c.ListIdx + 1 : ℝ) ^ 2

structure Good : Prop where
  pos : 0 ≤ c.fee
  target : c.target.defect (len C) ≤ c.fee
  source (j) : (c.source j).defect (len C) ≤ c.fee
  refines (j) : (c.source j).Refines (len C) c.target Prod.fst c.fee

structure Option (M : Layout X c.Edge) : Prop where
  blend : Layout.Blend c.source M c.fee
  refines : M.Refines (len C) c.target Prod.fst c.fee

variable [Abel D] [Measured D] {Ω : Type} (P : Panel Ω C D)

def Latches (e : c.Hi → Equiv.Perm Ω) (x y : Sb (P.J X)) (δ : ℝ) : Prop :=
  ∀ j, P.Latch (c.high j) e x y δ

private theorem arith {n δ ε : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ δ) (he : 0 ≤ ε) :
    let U := n * (ε + (2 * n + 1) * (ε + 3 * ε + δ))
    U + ε + U ≤ 100 * ((n + 1)^2 * ε + (n + 1)^2 * δ) := by
  dsimp
  apply sub_nonneg.mp
  ring_nf
  positivity

variable {c}
theorem Good.transfer [LengthComplete D] (hc : c.Good) {x y δ e}
    (hp : 0 ≤ δ) (hl : c.Latches P e x y δ) {M} (hm : c.Option M) :
    gap ((P.turnRel M (e ∘ Prod.snd)).push (P.comb c.target x)) (P.comb c.target y) ≤
      100 * (c.tax * c.fee + c.tax * δ) := by
  have h j := ((hl j).comb (hc.refines j)).mono (add_le_add (add_le_add hc.target le_rfl) le_rfl)
  apply (P.latch_blend hm.blend h).turn.trans
  exact (add_le_add (add_le_add le_rfl hm.blend.defect) le_rfl).trans
    (arith (by positivity) hp hc.pos)

end Campaign

namespace Session
open Filter Topology CutSeq

variable {τ : Type} {U : UFrame τ} {Ω ι : τ → Type} (S : Session U Ω)

section
variable [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)]

def comb (L : S.Layouts ι) : Ray S.cuts S.cuts :=
  ⟨fun i => (S.P i).comb (L i)⟩

variable {S} {L : S.Layouts ι}

private theorem rk_comb {i : τ} (x : S.cuts.L i) (L : S.Layouts ι) :
    |rk ((S.comb L).atIndex i x) - rk x| ≤ 2 * (L i).defect (len _) := by
  let R := (S.P i).J.relMap (L i).pack
  let a := R.flip.push x
  let b := (S.P i).bobbin (L i) a
  have hb : rk b = rk a := Grading.rk_grSub ..
  rw [two_mul]
  apply (abs_sub_le _ (rk b) _).trans
  have h : R.defect (len _) = _ := (S.P i).scales_J.defect_eq _
  exact add_le_add ((R.push_change (len _) b).trans h.le)
    (by rw [hb]; exact (R.flip.push_change (len _) x).trans ((R.defect_flip _).trans h).le)

theorem Clean.sound_comb (hL : S.Clean L) : (S.comb L).Sound := by
  have hm i : Monotone ((S.comb L).atIndex i) := fun _ _ h =>
    gap_nonpos.mp (((S.P i).comb_gap ..).trans (gap_nonpos.mpr h))
  let f : Map S.cuts S.cuts :=
    { micro := (S.comb L).atIndex
      mono := .of_forall hm
      rk_eq := by
        intro x
        apply Map.rk_lims_eq_of_sub
        apply squeeze_zero_norm (fun i => rk_comb (x i) L)
        unfold Clean at hL
        simpa using hL.const_mul 2
      mass_eq := rfl }
  exact f.sound

attribute [local instance] CutSeq.latMetric

theorem Clean.comb_fixed (hL : S.Clean L) {x} (hx : S.SplitScore L x) :
    S.comb L x = x := by
  ext t
  rw [hL.sound_comb.ge]
  refine splitCuts_induction (p := fun z => (S.comb L).cut z = z)
    (isClosed_eq hL.sound_comb.continuous_cut continuous_id) ?_ (hx t)
  intro a ha
  rw [packed, hL.sound_comb.cut_lim]
  refine S.cuts.lim_eq_of_error hL (.of_forall fun i => ?_)
  have h := (S.P i).comb_stamp (L i) (a i)
  rw [bobbin, (ha i).grade] at h
  exact h

end

/-- A campaign sequence with errors negligible after reassembly. -/
structure Circuit (S : Session U Ω) where
  c (i) : Campaign (S.X i)
  good : ∀ᶠ i in U.f, (c i).Good
  rate : Tendsto (fun i => (c i).tax * (c i).fee) U.f (𝓝 0)

namespace Circuit
variable {S} (w : S.Circuit)

abbrev Lo (i) := (w.c i).Lo
abbrev Hi (i) := (w.c i).Hi
abbrev Edge (i) := (w.c i).Edge
abbrev target : S.Layouts w.Lo := fun i => (w.c i).target

def Option (M : S.Layouts w.Edge) : Prop :=
  ∀ᶠ i in U.f, (w.c i).Option (M i)

abbrev grade := S.comb w.target

theorem fee : Tendsto (fun i => (w.c i).fee) U.f (𝓝 0) := by
  apply squeeze_zero' (w.good.mono fun _ h => h.pos) _ w.rate
  filter_upwards [w.good] with i h
  exact le_mul_of_one_le_left h.pos
    (one_le_pow₀ (by simp))

theorem clean : S.Clean w.target :=
  Clean.of_rate w.fee (w.good.mono fun _ h => h.target)

theorem sound : w.grade.Sound := w.clean.sound_comb

theorem fixed {x} (hx : S.SplitScore w.target x) : w.grade x = x := w.clean.comb_fixed hx

variable {w} {M : S.Layouts w.Edge}

theorem Option.clean (h : w.Option M) : S.Clean M :=
  Clean.of_rate w.fee (h.mono fun _ h => h.blend.defect)

theorem Option.refines (h : w.Option M) : S.Refines M w.target (fun _ => Prod.fst) :=
  Refines.of_rate w.fee (h.mono fun _ h => h.refines)

end Circuit
end Session
end OAI.NumberTheory.Langlands.Panel
