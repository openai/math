module

public import OAI.NumberTheory.Langlands.LatticeModifications.Program.Gavel
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Relay

/-!
# Rank, energy and saturation on the relayed assay

Assuming validity and scalar upper estimates (for energy,
caller supplies the scalar comparison).
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open Filter Program AG Wall
open scoped Ac _root_.Topology

variable [GenericKit.{0}] [Serre.Available.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {f : Fleet R p} {j : Program f U l y}
  {Ω : Type*} [MeasurableSpace Ω]
  [U.CI] [Nonempty f.Single]
  {A : Assay j.poses Ω} {s : Ω → f.Single} {hv : j.Valid}

namespace Relay
variable (a : Relay j A s) (r : I → Reading Ω) {b c : j.price}
include a

lemma fee_sub_le {h g : j.sky → ℝ} (hh : Plays hv b h)
    (hg : Plays hv c g) {d} (bd : ∀ e, value hv h e - value hv g e ≤ d) :
    A.pressure U.f r b - A.pressure U.f r c ≤ d := by
  rw [a.pressure hh.shadows.top (hh.regular _),
      a.pressure hg.shadows.top (hg.regular _)]
  exact hh.transfer _ hg bd


lemma fee_energy {h g : j.sky → ℝ} (hh : Plays hv b h)
    (hg : Plays hv c g) {d} (incl : ∀ e, env hv h e ≤ env hv g e)
    (bd : ∀ e, value hv g e - value hv h e ≤ d) :
    A.Energy U.f r b c d := by
  have eq e : value hv (fun x => max (g x) (h x)) e = value hv g e := by
    unfold value env
    rw [((hg.forms e).max (hh.forms e)).env, sup_eq_left.mpr (incl e)]
  have mix : A.pressure U.f r (fun x => max (c x) (b x)) = A.pressure U.f r c :=
    le_antisymm
      (sub_nonpos.mp (a.fee_sub_le r (hg.max hh) hg fun e => sub_nonpos.mpr (eq e).le))
      (sub_nonpos.mp (a.fee_sub_le r hg (hg.max hh) fun e => sub_nonpos.mpr (eq e).ge))
  refine ⟨a.fee_sub_le r hg hh bd, ?_, ?_⟩
  · unfold Assay.difference Assay.mixed
    simp only [sub_zero, mix, sub_self]
  · have : Assay.mixed c b 0 = fun x => max (c x) (b x) :=
      funext fun x => by unfold Assay.mixed; rw [sub_zero, max_comm]
    rw [Assay.difference, this, mix]

variable {R₀ : Roster} {Q : Shape R₀} {O : Layer Q} {M : Farm O}
  {w : Ward M j.sky} (hit : Gavel hv w)
  {d e : VDivR M.param}
  (hb : Shadows U j.tier b (w.fee d)) (hc : Shadows U j.tier c (w.fee e))
include hit


include hb hc

lemma relative_of :
    A.Relative U.f r b c :=
  a.relative hb.top hc.top ((hit.plays hb).regular _) ((hit.plays hc).regular _)
    fun t => ((hit.plays hc).max (hit.plays_shift hb t)).regular _

lemma rank_of {u D : ℝ}
    (tail : ∀ i, TailLE
      (w.tab (sheet hv i).surface j.home (d + (-u / w.depth) • VDivR.scalar _))
      (w.tab (sheet hv i).surface j.home e) D) :
    A.Rank U.f r b c u D := by
  apply a.rank hb.top hc.top ((hit.plays hc).regular _)
  refine tail_of_plays (hit.plays_shift hb) (hit.plays hc) (fun _ => a.fair _) ?_
  intro i
  rw [hit.env_eq (hit.shift_fee d (-u))]
  exact tail i

omit hb hc

lemma upper_of {J} (hJ : J ∈ M.special.gd.weak) (hL : J - w.L ∈ M.special.gd.weak) :
    A.Upper U.f r (w.σ * w.C.gross J) :=
  a.upper (hit.upper_const hJ hL (fun _ => a.fair _))

lemma saturates_of {v} (full : ∀ e, (sheet hv e).surface.Shelf j.home v) :
    A.Saturates U.f r v :=
  a.saturates ((hit.saturation full).1 _)

end Relay
end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
