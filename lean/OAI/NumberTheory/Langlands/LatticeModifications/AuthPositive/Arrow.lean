module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.LiftAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridBasic
import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Lifting comparison arrows

One-grid, many contributions. Given a family of arrows with positive source and target T at
the grid, generating T on that grid, we can construct an arrow out of T by prescribing the
precompositions (under compatibility visible at that grid).
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive

open Pair
open scoped Ac RankMetric

open Filter Topology

variable {s : Format}
  {D : TriCat.{0}} {E : Ac.{0}} [Abel E]
  {R : Screen s D E} {T Z : D.ac}

/-- Jointly onto. -/
@[expose] def Generates {A B : E} {I : Type*} (q : I → Mor A B) : Prop :=
  ∀ S : Sb B, (∀ i, (q i).range ≤ S) → S = ⊤

theorem Generates.ext {A B C : E} {I : Type*} {q : I → Mor A B} (h : Generates q)
    {f g : Mor B C} (e : ∀ i, q i ≫ₐ f = q i ≫ₐ g) : f = g := by
  apply sub_eq_zero.mp
  rw [← Mor.aid_seq (f - g), ← Mor.range_le_ker_iff]
  rw [h (f - g).ker (fun i => by rw [Mor.range_le_ker_iff, Mor.seq_sub, e, sub_self])]
  exact le_top

private structure Trial (d : ∀ i, Mor (R.view i T) (R.view i Z)) where
  A : D.ac
  pos : R.grid.Pos A
  p : Mor A T
  g : Mor A Z
  comm (i) : (R.view i).map p ≫ₐ d i = (R.view i).map g

variable {d : ∀ i, Mor (R.view i T) (R.view i Z)}

private instance : Preorder (Trial d) where
  le a b := ∃ u, u ≫ₐ b.p = a.p ∧ u ≫ₐ b.g = a.g
  le_refl _ := ⟨aid _, by simp⟩
  le_trans a b c := by
    rintro ⟨u,e,f⟩ ⟨v,h,j⟩
    exact ⟨u ≫ₐ v, by simp [h,j,e,f]⟩

private theorem directed (h : R.grid.Good) : IsDirectedOrder (Trial d) := by
  constructor
  intro a b
  refine ⟨⟨bip a.A b.A, h.ext a.pos b.pos (D.biprod_tri ..).ext,
    bip.desc a.p b.p, bip.desc a.g b.g, ?_⟩,
    ⟨bip.inl, bip.inl_desc .., bip.inl_desc ..⟩,
    ⟨bip.inr, bip.inr_desc .., bip.inr_desc ..⟩⟩
  intro i
  apply ((R.view i).bipIso _ _).inv_epic.cancel.mp
  rw [← Mor.seq_assoc, AF.bipIso_desc, AF.bipIso_desc]
  apply bip.ext_out <;> simp [a.comm,b.comm]

private theorem chain {A B : Type*} [Preorder A] [IsDirectedOrder A] [Nonempty A]
    {L : Filter B} [L.IsCountablyGenerated] {f : A → B} (h : Tendsto f atTop L) :
    ∃ w : ℕ → A, (∀ n, w n ≤ w (n+1)) ∧ Tendsto (fun n => f (w n)) atTop L := by
  obtain ⟨s,b⟩ := L.exists_antitone_basis
  have e n (x : A) := ((eventually_ge_atTop x).and
    (b.1.tendsto_right_iff.mp h n trivial)).exists
  choose p hp using e
  let u : ℕ → A := Nat.rec (Classical.ofNonempty : A) p
  refine ⟨fun n => u (n+1), fun n => (hp _ _).1, b.1.tendsto_right_iff.mpr fun n _ =>
    (eventually_ge_atTop n).mono ?_⟩
  exact fun m hm => b.2 hm (hp _ _).2

variable [Measured E] [LengthComplete E]

private theorem realizes [Finite s.Label]
    (h : R.grid.Good) (one : Draft.OneGrid R)
    (gen : ∀ i S, (∀ t : Trial d, ((R.view i).map t.p).range ≤ S) → S = ⊤)
    (pos : R.grid.Pos T) (pz : R.grid.Pos Z) :
    ∃ f : Mor T Z, ∀ i, (R.view i).map f = d i := by
  let r (t : Trial d) (i : s.Label) := ((R.view i).map t.p).range
  have : Nonempty (Trial d) := ⟨⟨0,h.zero,0,0,by simp⟩⟩
  have : IsDirectedOrder (Trial d) := directed h
  have hr : Tendsto r atTop (𝓝 (fun _ => ⊤)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have m : Monotone (fun t => r t i) := by
      rintro a b ⟨u,e,-⟩
      dsimp only [r]
      rw [← e, AF.map_seq]
      exact Mor.range_seq_le ..
    have l := tendsto_atTop_iSup m
    rw [gen i _ (fun t => le_iSup (fun t => r t i) t)] at l
    exact l
  obtain ⟨w,hw,hr⟩ := chain hr
  have feeds : Draft.Feeds R (fun n => (w n).p.untri) := by
    refine ⟨pos, fun n => (w n).pos, ?_, fun i => ?_⟩
    · intro n
      obtain ⟨u,e,-⟩ := hw n
      exact ⟨u.untri,e⟩
    · have r' := tendsto_pi_nhds.mp hr i
      have l := (continuous_rk.tendsto _).comp r'
      rw [Sb.rk_top] at l
      have k := (tendsto_const_nhds (x := len E (R.view i T))).sub l
      rw [sub_self] at k
      exact k
  obtain ⟨f,e,-⟩ := one feeds (Z := D.unpack Z) pz
    (fun n => (w n).g.untri) (fun n =>
      let ⟨u,a,b⟩ := hw n; ⟨u.untri,a,b⟩) (fun n i => by
      change ((R.view i).map (w n).p).ker ≤ ((R.view i).map (w n).g).ker
      rw [← (w n).comm]
      exact Mor.ker_le_seq ..)
  let f' : Mor T Z := f
  refine ⟨f', fun i => ?_⟩
  apply sub_eq_zero.mp
  rw [← Mor.aid_seq (_ - d i), ← Mor.range_le_ker_iff]
  refine le_top.trans (le_of_tendsto (tendsto_pi_nhds.mp hr i) (Eventually.of_forall fun n => ?_))
  have ef : (w n).p ≫ₐ f' = (w n).g := e n
  apply Mor.range_le_ker_iff.mpr
  rw [Mor.seq_sub, ← AF.map_seq, ef, (w n).comm, sub_self]

variable {A : D.ac} {I : Type*}

/-- Construct arrows out of the target, on a single grid. -/
theorem lift [Finite s.Label] (h : R.grid.Good) (one : Draft.OneGrid R)
    (q : I → Mor A T) (g : I → Mor A Z)
    (src : R.grid.Pos A) (pos : R.grid.Pos T) (pz : R.grid.Pos Z)
    (gen : ∀ i, Generates (fun k => (R.view i).map (q k)))
    (c : ∀ i, ∃ m, ∀ k, (R.view i).map (q k) ≫ₐ m = (R.view i).map (g k)) :
    ∃! f : Mor T Z, ∀ k, q k ≫ₐ f = g k := by
  choose d c using c
  obtain ⟨f,e⟩ := realizes (d := d) h one
    (fun i S w => gen i S fun k => w ⟨A,src,q k,g k,(c · k)⟩)
    pos pz
  have hg k : q k ≫ₐ f = g k := h.hom_ext src pz fun i => by
    change (R.view i).map _ = (R.view i).map _
    rw [AF.map_seq,e,c]
  exact ⟨f,hg, fun f' hf => h.hom_ext pos pz fun i =>
    (gen i).ext fun k => by
      change (R.view i).map _ ≫ₐ (R.view i).map f' =
        (R.view i).map _ ≫ₐ (R.view i).map f
      rw [← AF.map_seq, ← AF.map_seq,hg,hf]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive
