module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.TraceChargeSalary
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Price
public import OAI.NumberTheory.Langlands.Credited

/-!
# Denomination bridge

Compare state and creation price. Credit rankSalary from-width via terminal visits.
These statements are unary, don't involve the choice of request(s),
nor require that one's state was earned by a payment.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

section

variable {p : Nat.Primes} {l : S.Scope p} (g : Rise l Unit)
  [ChowBM (l.roster Unit).k] [Biv (Space (l.roster Unit).k)]
  [Good (pt (l.roster Unit).k)]
  [MarkActionLaws (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]

/-- State for a creator's price on a plaque weight. -/
def mark (made : Powers g → Corr (l.roster Unit).p (l.roster Unit).k [] (plan g).word)
    (w : (Canvas.smooth (l.setting Unit)).space) : State g (.smooth _) :=
  fun e => MarkCH.act _ (made e) (MarkCH.std _ w)

end

variable
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  [Serre.Available.{0}] [Reamp.{0}] [W.Installed] [Payroll W]
  {c : Census}
  (s : Siting W)
  [ChowBM s.roster.k] [Biv (Space s.roster.k)] [Good (pt s.roster.k)]
  [WTProgram s.roster] [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]

section

variable {s}
  (z : Visit s) (k : Caliber s.g c) (mode : Seal.Mode)
  {C : Canvas (s.P.l.setting Unit)}
  {ι : Type*}

section

variable {E : Type} {M : Type*} {N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  (P : Finset E) (f : E → M →ₗ[ℂ] N)

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [VelocityKit] [Serre.Available] [Reamp]

private lemma salary_sum_aux (α : ι → E → M) (t : Finset ι) :
    ∑ e ∈ P, f e ((∑ i ∈ t, α i) e) = ∑ i ∈ t, ∑ e ∈ P, f e (α i e) := by
  simp only [Finset.sum_apply, map_sum]
  rw [Finset.sum_comm]

private lemma salary_smul_aux (r : ℂ) (α : E → M) :
    ∑ e ∈ P, f e ((r • α) e) = r • ∑ e ∈ P, f e (α e) := by
  simp only [Pi.smul_apply, map_smul, Finset.smul_sum]

end

omit [Reamp] [W.Installed] in
lemma Visit.salary_sum (α : ι → State s.g C) (t : Finset ι) :
    z.salary k mode C (∑ i ∈ t, α i) = ∑ i ∈ t, z.salary k mode C (α i) :=
  salary_sum_aux (Finset.Iic (plan s.g).dim) (fun e =>
    (s.P.widthWage (beta s.g) s.G s.j k.k mode z.wide z.deck z.m).wide () (mid S) e C) α t

omit [Reamp] [W.Installed] in
lemma Visit.salary_smul (r : ℂ) (α : State s.g C) :
    z.salary k mode C (r • α) = r • z.salary k mode C α :=
  salary_smul_aux (Finset.Iic (plan s.g).dim) (fun e =>
    (s.P.widthWage (beta s.g) s.G s.j k.k mode z.wide z.deck z.m).wide () (mid S) e C) r α

variable (s)
  {I J : Type} {U : UFrame I} {V : UFrame J}
  (b : U.Branch V) (w : J → ℝ) (i : s.P.SeatPad U)

lemma rankSalary_sum (α : ι → State s.g C) (t : Finset ι) :
    rankSalary s k mode b w i C (∑ j ∈ t, α j) = ∑ j ∈ t, rankSalary s k mode b w i C (α j) :=
  salary_sum_aux (Finset.Iic (plan s.g).dim) (fun e =>
    (s.P.rankWage (beta s.g) s.G s.j k.k mode b w i).wide () (mid S) e C) α t

lemma rankSalary_smul (r : ℂ) (α : State s.g C) :
    rankSalary s k mode b w i C (r • α) = r • rankSalary s k mode b w i C α :=
  salary_smul_aux (Finset.Iic (plan s.g).dim) (fun e =>
    (s.P.rankWage (beta s.g) s.G s.j k.k mode b w i).wide () (mid S) e C) r α

end

/-- Width postings chosen at terminal deck. Value for H < 1 not specified for use. -/
def postSalary (k : Caliber s.g c) (mode : Seal.Mode)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) : s.P.Posting s.P.pol s.G mode :=
  fun H => ∑ e ∈ Finset.Iic (plan s.g).dim,
    ((s.P.till (beta s.g) s.G s.j k.k mode).localWidth H).wide () (mid S) e C (α e)

variable (c)
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]

/-- Denomination bridge. -/
structure Denom : Prop where
  terminal {H : ℝ} (u : 1 ≤ H) :
    s.P.ActDeck s.G {(s.P.terminal s.P.pol).card} (s.P.terminal s.P.pol).data (fun _ => H)
  credited (k : Caliber s.g c) (mode)
      {I J : Type} {U : UFrame I} {V : UFrame J}
      {b : U.Branch V} {w : J → ℝ} {i : s.P.SeatPad U}
      (far : b.Far w) (fit : (s.P.patch I).Fits ⊤ s.G s.P.face i) (C α) :
    s.P.Credited s.P.pol s.G mode b w i (postSalary s k mode C α)
      (rankSalary s k mode b w i C α)
  rank_mark (k : Caliber s.g c) (mode)
      {I J : Type} {U : UFrame I} {V : UFrame J}
      {b : U.Branch V} {w : J → ℝ} {i : s.P.SeatPad U}
      (far : b.Far w) (fit : (s.P.patch I).Fits ⊤ s.G s.P.face i) (made chip) :
    rankSalary s k mode b w i _ (mark s.g made chip) = fun Z =>
      (s.P.rankWage (beta s.g) s.G s.j k.k mode b w i).price () (mid S) made Z chip
  width_mark (z : Visit s) (k : Caliber s.g c) (mode) (made chip) :
    z.salary k mode _ (mark s.g made chip) = fun Z =>
      (s.P.widthWage (beta s.g) s.G s.j k.k mode z.wide z.deck z.m).price () (mid S) made Z chip

variable {c s} (d : Denom c s)

/-- Terminal visit at given width. -/
abbrev Denom.termVisit {H : ℝ} (u : 1 ≤ H) : Visit s :=
  ⟨_, _, H, u, d.terminal u, Payroll.warranty s.P.toDonor⟩

lemma postSalary_H {H : ℝ} (u : 1 ≤ H) (k : Caliber s.g c) (mode)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    postSalary s k mode C α H = (d.termVisit u).salary k mode C α := by
  unfold postSalary Solo.Pulp.till
  simp only [dite_eq_left u]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
