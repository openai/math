module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Vault
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Teller

import OAI.Analysis.Langlands.Growth.Tactic


/-!
# Low price

Pricing and coverage via radial probes and sparse tests, through
the worker stock, from the rectangular solvency guarantees.
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Vault

open CategoryTheory.Langlands

open scoped Ac
open Lab Bays

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
variable {m : Micro} {B : ℝ} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c}

variable {r : Vault A h m B} {v : Vocalist A p C} {a : Arcade m B}
  {k : r.M.Cuts v.vox} {f : r.M.Prep v.vox}

def Valid.arcade (h : r.Valid v) {u H} (t : Counter B u H) : Arcade m B where
  u := u
  H := H
  fast := h.fast
  cash := h.cash
  pos := t.pos
  lower := t.lower
  upper := t.upper.trans (by growth [h.cash.lo,t.pos])

lemma Valid.card (h : r.Valid v) : (Fintype.card r.Index : ℝ) ≤ B+1 := by
  unfold Index
  rw [Fintype.card_option]
  push_cast
  linarith [h.count]

lemma Valid.cover_dust (h : r.Valid v) (a : Arcade m B) :
    (∑ _i : r.Index, a.dust) * (∏ i, r.credit v i) ≤ r.purse v a := by
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  unfold purse
  refine mul_le_mul_of_nonneg_right ?_ (r.weight_pos v).le
  apply mul_le_mul_of_nonneg_right _ a.dust_pos.le
  exact h.card.trans (by growth [a.riches])

lemma Valid.cover_tick (h : r.Valid v) (a : Arcade m B) :
    (∑ _i : r.Index, a.tick) ≤ a.u / B := by
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  growth unfold [Arcade.tick] [a.scope,h.card,Nat.cast_nonneg (α := ℝ) (Fintype.card r.Index)]

lemma Valid.cover_bend (h : r.Valid v) (a : Arcade m B) :
    (∑ _i : r.Index, a.bend) + a.bump ≤ a.u / B := by
  rw [Arcade.bump]
  have hb : (∑ _i : r.Index, a.bend) ≤ a.u / B / 2 := by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    growth unfold [Arcade.bend] [a.scope,h.card,Nat.cast_nonneg (α := ℝ) (Fintype.card r.Index)]
  linarith

variable [BT.AptAPI.{0}]
  {ι : Type} [Fintype ι] {x : ι → r.w.Songs h p}

lemma Valid.pardons (h : r.Valid v) (hx : ∀ j, r.Test v (x j))
    {l : PartsCut v.rep r.bank}
    (p : ∀ i, gap (genRed a.H (k i)) (genRed a.H (l (some i))) ≤
      a.dust * r.credit v (some i)) :
    Pardons (fun j => genRed a.H (r.cache v (x j))) (genRed a.H (r.screen v k))
      (genRed a.H (curtain v.rep r.bank l)) (r.purse v a) := by
  refine (Bays.pardons v.rep r.bank h.simple ?_ (fun j => h.slips (hx j))
    (fun _ => a.dust_pos.le) (fun i => (r.credit_pos v i).le)).mono
      le_rfl le_rfl le_rfl (h.cover_dust a)
  rintro (_|i) <;> apply Pardons.basic
  · rw [Press.allCuts,genRed_bot]; exact (gap_nonpos.mpr bot_le).trans (by positivity)
  exact p i

variable [TangentAPI.{0,0}] [ResidueKit.{0}]

lemma Solvent.coverage (s : r.Solvent v f) {x} (hx : r.Test v x)
    {l : ℝ} (hh : r.b.HidesFilm B k a.u a.H (r.hire.film x) l) :
    Sealed (((win a.H).map (r.M.mask f k)).push (r.w.ticket v.vox a.H x))
      l (r.w.toll a.u) := by
  apply s.seals hx
  rcases hh with h | ⟨d,hd,hides⟩
  · exact .free h (r.purse_pos v a).le
  let e (i : r.Index) := i.elim 0 d - a.tick
  refine (Bays.blackout v.rep r.bank s.simple (a := e) ?_ (s.slips hx)).weakens
    le_rfl le_rfl ?_ (s.cover_dust a)
  · rintro (_|i)
    · exact .free (sub_nonpos.mpr a.tick_pos.le) (by positivity)
    exact (hides i).blackout s.singer (s.tunes hx _) (s.size _)
  · dsimp only [e]
    rw [Finset.sum_sub_distrib,Fintype.sum_option]
    simpa using (le_sub_iff_add_le.mpr ((add_le_add le_rfl (s.cover_tick a)).trans hd))

lemma Solvent.low (s : r.Solvent v f) (ret : Returns C) (grade : SparseGrade v.vox)
    {d : r.b.Tests v.choir r.g} (fit : r.b.TestsFit v.choir m B a.u d)
    (protected' : ∀ i, r.b.Small B k a.H i (d (some i)).net)
    (hx : ∀ i, r.Test v (x i))
    {l u : ι → ℝ}
    (fees : ∀ i, r.b.Fees v.choir m B a.u a.H d (r.hire.film (x i)) (l i) (u i)) :
    Pays a.H (fun i => ((win a.H).map (r.M.mask f k)).push (r.w.ticket v.vox a.H (x i)))
      r.w.target l u (r.w.toll a.u) := by
  have tell (j : r.Index) : ∃ g : Registrar (v.rep.wire (r.bank j)),
      Teller v (r.energy v j) a (d j) g.f := by
    obtain ⟨_,g,t⟩ := teller_exists s.singer ret grade (fit j) (s.size j)
    exact ⟨⟨_,g⟩,t⟩
  choose g t using tell
  obtain ⟨f,vf,q⟩ := hawk v.rep r.bank s.simple a.H g
    (fun j => genRed_kill (t j).fen a.H)
  have pd := s.pardons hx
    (l := fun j => fen v (r.energy v j) (d j).net) (fun i => Haze.fen (protected' i))
  refine s.pays hx (vf.secure pd (r.purse_pos v a).le) ?_
  intro i
  constructor
  · rcases (fees i).low with low | ⟨c,low,le⟩
    · exact Sealed.free low (by positivity)
    have e := q false _ (fun j => c j - a.tick) (fun _ => a.dust) _
      (fun j => (t j).low (s.tunes (hx i) j) (low j)) (s.slips (hx i))
    rw [Finset.sum_sub_distrib] at e
    exact Sealed.weaken e
      (le_sub_iff_add_le.mpr ((add_le_add le_rfl (s.cover_tick a)).trans le))
      (s.cover_dust a)
  · intro lt
    obtain ⟨c,high,le⟩ := (fees i).high.resolve_left lt.not_ge
    have e := q true _ (fun j => c j + a.bend) (fun _ => a.dust) _
      (fun j => (t j).high (s.tunes (hx i) j) (high j)) (s.slips (hx i))
    rw [Finset.sum_add_distrib] at e
    exact Exhibit.weaken e (by linarith only [le,s.cover_bend a]) (s.cover_dust a)

/-- Economic guarantee at the press. -/
theorem Solvent.license (s : r.Solvent v f) (ret : Returns C) (grade : SparseGrade v.vox) :
    r.b.License B r.L r.hire f where
  coverage _ _ _ t _ hx _ hh := s.coverage (a := s.arcade t) hx hh
  low _ _ _ t _ fit k _ _ _ _ _ hx fees := s.low (a := s.arcade t) ret grade fit k hx fees

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Vault
