module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Zoom
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStageExist

/-! # Dial bounds -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

lemma InShell.exp {K : Type} [NontriviallyNormedField K] {d} {y : Vec d K} {Ω}
    (h : InShell Ω y) (i) :
    Real.exp (-heights y i) = ‖y i‖ := by
  rw [heights,neg_neg,Real.exp_log (norm_pos_iff.mpr (h.1 i))]

namespace Foil.Shines

open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level] {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
open Shape MulOpposite Filter _root_.Topology
open scoped Ultra

variable {l : Lantern H} {t : unitBall F.K}

variable {c : Foil l F} (k : c.Shines)

include k

private lemma relay_small (j) : ∃ b < 1, ∀ x, c.Open x →
    ‖(x (l.relay.S j) : unitBall F.K)‖ ≤ b := by
  let w := c.scale ^ (j.val+1)
  have wp : 0 < w := pow_pos k.scale_pos _
  refine ⟨Real.exp (-w), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr wp), ?_⟩
  intro x hx
  have h := hx.2.2.2
  change ‖(l.relay.sprig x).y j‖ ≤ _
  rw [← h.exp]
  rw [k.band] at h
  exact Real.exp_le_exp.mpr (neg_le_neg (h.2 j trivial).1.le)

lemma time_small : ‖c.t‖ < 1 := by
  by_contra! h
  exact (neg_pos.mp k.pos).not_ge (Real.log_nonneg h)


lemma closes_small (a) (ha : l.site a = 0) : ∃ b < 1, ∀ x, c.Open x →
    ‖(x a : unitBall F.K)‖ ≤ b := by
  by_contra! bad
  obtain ⟨u,-,hu,hlim⟩ := exists_seq_strictMono_tendsto (1 : ℝ)
  choose x hx big using fun i => bad (u i) (hu i)
  let U : UFrame ℕ := ⟨Ultrafilter.of atTop⟩
  obtain ⟨T⟩ := TwoStage.nonempty F U
  let p := primeMap (fling U x ≫ crumb T) ⊥
  have criterion (a) : a ∈ p.asIdeal ↔
      ∃ b < 1, ∀ᶠ i in U.f, ‖(x i a : unitBall F.K)‖ ≤ b :=
    crumb_zero T x a
  have site a (h : a ∈ p.asIdeal) : l.site a = 0 := by
    obtain ⟨_,hb,h⟩ := (criterion _).mp h
    obtain ⟨i,hi⟩ := h.exists
    exact (ConcreteCategory.congr_hom ((l.closes_iff _).mp (hx i).1) a).symm.trans
      (F.residue_eq_zero.mpr (hi.trans_lt hb))
  have ht := (criterion l.raw.t).mpr
    ⟨_, k.time_small, .of_forall fun i => (congrArg (fun y : unitBall F.K => ‖y‖) (hx i).2.1).le⟩
  have w j := (criterion (l.raw.w j)).mpr
    ⟨_, k.small j, .of_forall fun i => (congrArg (fun y : unitBall F.K => ‖y‖) ((hx i).2.2.1 j)).le⟩

  have step j : l.raw.S j ∈ p.asIdeal := by
    obtain ⟨_,hb,e⟩ := k.relay_small j
    have h := (criterion (l.relay.S j)).mpr ⟨_,hb,.of_forall fun i => e _ (hx i)⟩
    exact (p.asIdeal.add_mem_iff_left (Ideal.mul_mem_right _ _ ht)).mp h
  obtain ⟨b,hb,e⟩ := (criterion _).mp (l.isolated _ site ht w step _ ha)
  obtain ⟨i,e,h⟩ := (e.and ((hlim.eventually (lt_mem_nhds hb)).filter_mono
      (Ultrafilter.of_le _))).exists
  exact (big i).not_ge (e.trans h.le)


lemma dial_small (still : StillCenter s₀) :
    ∃ b, 0 < b ∧ b < 1 ∧ ∀ τ a, c.deck.Has a → ∀ i,
      ‖c.dial τ a i‖ ≤ ‖(Lantern.finger τ i : unitBall F.K)‖ * b := by
  have : ∀ᶠ b in 𝓝[<] 1, ∀ j x, c.Open x → ‖(x (l.raw.z j) : unitBall F.K)‖ ≤ b := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨_,hb,e⟩ := k.closes_small _ (Lantern.site_z still j)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hb)]
      with b hb x hx using (e x hx).trans hb.le
  obtain ⟨b,hb,b0,g⟩ := (eventually_mem_nhdsWithin.and (Eventually.and
    (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)) this)).exists
  refine ⟨b,b0,hb,fun τ a ha i => ?_⟩
  obtain ⟨x,hx,rfl⟩ := k.lift a ha
  erw [k.zoom hx ha,Lantern.zoom]
  exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (g _ x hx) (norm_nonneg _))

end Foil.Shines
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
