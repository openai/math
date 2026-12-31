module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.CoatAlarm
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Mixed pricing

Given the geometry of one plan in a heated setup, and vault solvency,
we obtain high pricing with arbitrary detector masks; also mixed pricing
through arbitrarily large windows with no masks.
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Setup

open CategoryTheory.Langlands

open scoped Ac
open Lab Bays

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
variable {m : Micro} {B : ℝ} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c}
open EN

variable {t : Tuner} {s : ℝ}
  (q : Setup A t h s) (v : Vocalist A p C) (M : q.Layout)

abbrev vault : Vault A h q.m (cap s) where
  w := q.w
  R := q.R
  hire := q.hire
  b := q.band
  L := body s
  g := q.g
  M := M

abbrev Beam := Glass v.geo q.work q.R

variable (a : Arcade q.m (cap s))
  (P : q.R.Plan q.g) (F : q.R.Swatches h)

/-- The glass of mixed probes, reading bills on presentations.
The `coat` test needs only the bounded mask range of widths. -/
structure Spot (g : q.Beam v) : Prop where
  fit : P.Fits q.level s a.u
  cool : g.Cool a
  reads (x : q.w.Songs h p) : q.Testable v.vox x →
    ∀ T : q.R.Film h p, Reel.Reasonable T (body s) →
    (∀ i, Mimes q.m s a.u ((q.vault M).echo v x i) (q.echo v.choir T i)) →
    ∀ b : q.R.Paint h p, b.Presents s a.u P F T →
      g.Reads a ((q.vault M).pool v x) (b.bill q.m P.full)
  coat (i) (width : a.H ≤ a.u*cap s) :
    ∃ (y : ∀ j, Echo v.geo (q.bank j)) (c c₀ : ℝ),
      (∀ t : ℝ, (signal q.bank y).point t = g.z (t • (P.coat i).t)) ∧
      (∀ j, j ≠ i → y (some j) = 0) ∧
      (g.slit a (P.coat i)).hi < c₀ + c ∧
      (∀ x, q.Testable v.vox x →
        AllowsFree a (y none) c₀ ((q.vault M).echo v x none)) ∧
      (∀ x w, x.energy q.m = q.energy v.choir (some i) →
        q.Repels v.choir a.u a.H P F i x w → Alarm a (y (some i)) c x w)

def Lit :=
  ∀ (a : Arcade q.m (cap s)) (P : q.R.Plan q.g) (F : q.R.Swatches h),
    P.Fits q.level s a.u → ∃ g, q.Spot v M a P F g

variable {q v M a P F}
  [BT.AptAPI.{0}] [TangentAPI.{0,0}] [ResidueKit.{0}]

namespace Spot

variable (ok : (q.vault M).Valid v) {g : q.Beam v} (z : q.Spot v M a P F g)
    {j : Mor (v.rep.wire q.work) (v.rep.wire q.work)}
    (hj : (gen C).map j = (g.stack a P).clerk)

include ok z

variable {x : q.w.Songs h p} (hx : q.Testable v.vox x)
    {H l u : ℝ}
    (hr : q.Rehearses v.choir a.u H P F (q.hire.film x) l u)

section

include hx hr

lemma lifts (lt : u < H) :
    g.Lifted a P ((q.vault M).pool v x) u := by
  obtain ⟨T,hT,m,r⟩ := hr
  obtain ⟨b,p,high⟩ := r.high.resolve_left lt.not_ge
  exact (z.reads x hx T hT m b p).raise z.fit z.cool (ok.energy hx) high

lemma limit (c : g.Credit a P) : l ≤ a.limit := by
  obtain ⟨T,hT,m,r⟩ := hr
  rcases r.low with h|⟨b,p,low⟩
  · exact h.trans a.limit_pos.le
  exact (z.reads x hx T hT m b p).bid_limit z.fit z.cool c (ok.energy hx) low

include hj

lemma deal : (q.vault M).RangeDeal v a ⟨_,j⟩ H x l u := by
  have e : a.dust * quota q.m ((q.vault M).value v) ≤ (q.vault M).purse v a := by
    rw [Vault.quota_value,Vault.purse]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    growth unfold [Arcade.ash] [a.riches,a.dust_pos]
  constructor
  · obtain ⟨T,hT,m,r⟩ := hr
    rcases r.low with h|⟨b,p,low⟩
    · exact Sealed.free h (by positivity)
    refine ((z.reads x hx T hT m b p).seals ok.singer z.cool z.fit hj
      (ok.bond hx) low).weaken le_rfl ?_
    exact (mul_le_mul_of_nonneg_right a.ticket_dust (by positivity)).trans e
  · intro lt
    exact ((z.lifts ok hx hr lt).delivers ok.singer z.cool z.fit hj
      (ok.bond hx) ok.count).weaken le_rfl e

end

include hj

lemma shield {f : M.Prep v.vox} {k : M.Cuts v.vox}
    (width : a.H ≤ a.u * cap s) {i : q.g.Color}
    (h : (q.shutter f k).Protected a.u a.H P F i) :
    (q.vault M).Shield v a ⟨_,j⟩ k i := by
  obtain ⟨y,q',q₀,ey,idle,cost,free,al⟩ := z.coat i width
  obtain ⟨n,hn,sm,r⟩ := h
  refine ok.shield hn sm (fun j => al _ _ (hn.energy j) (r j)) free idle ?_ cost
  intro t ht
  change Admits v j ((signal q.bank y).point t) _
  rw [ey]
  exact Rotor.admits_move ok.singer (g.at_zero a) hj (g.lit a _) (g.coat_mem a i)
    (g.step_zero ..) ht.le

end Spot

variable {f : M.Prep v.vox}

lemma Lit.high (s : (q.vault M).Solvent v f) (l : q.Lit v M)
    (k : M.Cuts v.vox) : (q.shutter f k).HighPrice := by
  intro u H t P fit F pr _ _ _ _ _ hx hr
  let a := s.arcade t
  obtain ⟨g,z⟩ := l a P F fit
  obtain ⟨j,hj⟩ := Rotor.exists_lens s.singer (g.at_zero a (P := P))
  exact s.pays hx
    (s.secure hx (fun i => z.shield s.toValid hj t.upper (pr i)))
    (fun i => (z.deal s.toValid hj (hx i) (hr i)).deals)

theorem Lit.license (s : (q.vault M).Solvent v f) (l : q.Lit v M)
    (ret : Returns C) (grade : SparseGrade v.vox) : q.License f :=
  q.license_iff.mpr ⟨s.license ret grade, l.high s⟩


theorem Lit.mixedPrice (ok : (q.vault M).Solvent v f) (z : q.Lit v M) :
    q.MixedPrice v.vox := by
  intro u H hu width P fit F _ _ x l r hx hr
  have hH := lt_of_lt_of_le (div_pos hu ok.cash.pos) width
  by_cases h : ∀ i, H ≤ r i
  · intro Z c d
    have e : (Finset.univ.sup fun i => spend (r i) (d i)) = ⊥ := by
      refine le_bot_iff.mp (Finset.sup_le fun i _ => (spend_anti (h i) _).trans ?_)
      rw [spend_killed (killed_win ..)]
    rw [e,gap_eq_zero.mpr bot_le,mul_zero]
    exact add_nonneg (gap_nonneg ..) (mul_nonneg (by unfold Stock.toll; positivity)
      (Finset.sum_nonneg fun _ _ => add_nonneg (thick_nonneg _) (thick_nonneg _)))
  let a : Arcade q.m (cap s) := ⟨u, u*cap s ^20, ok.fast, ok.cash, hu,
    by growth [ok.cash.lo,hu],le_rfl⟩
  obtain ⟨g,e⟩ := z a P F fit
  obtain ⟨j,hj⟩ := Rotor.exists_lens ok.singer (g.at_zero a (P := P))
  obtain ⟨i,ne⟩ := not_forall.mp h
  have c := (e.lifts ok.toValid (hx i) (hr i) (lt_of_not_ge ne)).credit
  exact ok.range (a := a) hx rfl hH.le (fun k => e.limit ok.toValid (hx k) (hr k) c)
    (fun k => e.deal ok.toValid hj (hx k) (hr k))

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Setup
