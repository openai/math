module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Defs
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Laws
import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Modify
import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Scores

/-!
# Compatibility of degree relaxation with modifications

Finitely many places, using matched lattices in the tower links (so the
changes are on bounded windows). Degree changes on any lift tend, in
the score sense, to the exact degree change downstairs. Thus the
certificate of relaxation persists, including with unchanged bias.
-/

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage WC
open Tower

variable {V I : Type} {wt : V → ℝ} {s : ScoreScale I} {W : I → WC wt}

abbrev BundleFam.modify (A : BundleFam W) (L : ∀ i, (A i).Bases)
    (hf : ∀ i, ∀ᶠ v in cofinite, L i v = (A i).base v) : BundleFam W :=
  fun i => (A i).modify (L i) (hf i)


namespace PortalFrame.Pass

variable {R : WC wt} {P : PortalFrame s W R.C R.motion}
variable {A B : BundleFam W} {a b : R.Bundle}
variable {c : P.cold.Link A.obj a.obj} {h : ∀ v, (P.swing v).TLink (A.loc v) (a.loc v)}
variable {d : P.cold.Link B.obj b.obj} {k : ∀ v, (P.swing v).TLink (B.loc v) (b.loc v)}

variable {p : P.Pass A a c h} {q : P.Pass B b d k}

/-- Data for modification. -/
structure Alter (p : P.Pass A a c h) where
  upper : ∀ i, (A i).Bases
  lower : a.Bases
  join (v) : (h v).Join (fun i => upper i v) (lower v)
  fin : ∀ᶠ v in cofinite, ∀ i, upper i v = (A i).base v

namespace Alter
variable (z : p.Alter)

theorem upper_fin (i) : ∀ᶠ v in cofinite, z.upper i v = (A i).base v :=
  z.fin.mono fun _ hv => hv i

theorem lower_fin : ∀ᶠ v in cofinite, z.lower v = a.base v :=
  z.fin.mono fun v hv => (z.join v).eq (p.join v) (.of_forall hv)

abbrev Upper := A.modify z.upper z.upper_fin
abbrev Lower := a.modify z.lower z.lower_fin

def prod (y : q.Alter) (r : p.Pair q) : r.Alter where
  upper i v := (z.upper i v).prod (y.upper i v)
  lower v := (z.lower v).prod (y.lower v)
  join v := (z.join v).prod (y.join v)
  fin := (z.fin.and y.fin).mono fun _ hv i => congrArg₂ Lat.prod (hv.1 i) (hv.2 i)

private def support : Finset V := (mem_cofinite.mp z.fin).toFinset

private theorem off {v} (hv : v ∉ z.support) : ∀ i, z.upper i v = (A i).base v :=
  not_not.mp fun hn => hv ((mem_cofinite.mp z.fin).mem_toFinset.mpr hn)

private def delta (i) (X : (A i).obj.Cut) :=
  ∑ v ∈ z.support, wt v * ((A i).red v X).idx (z.upper i v) ((A i).base v)

private def loss (i) :=
  ∑ v ∈ z.support, wt v * gap (z.upper i v) ((A i).base v)

private theorem delta_le (i X) : z.delta i X ≤ z.loss i :=
  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (Sub.idx_le_gap ..) (R.pos v).le

private theorem loss_bound : s.Bound z.loss := by
  apply ScoreScale.Bound.sum
  intro v _
  exact (((z.join v).reads_gap (p.join v)).bound.congr fun i =>
    by rw [(W i).unit, one_mul]).const_mul (wt v)

private def change (X : a.obj.Cut) :=
  ∑ v ∈ z.support, wt v * (a.red v X).idx (z.lower v) (a.base v)

private theorem reads (X : A.obj.Cuts) :
    s.Reads (fun i => z.delta i (X i)) (z.change (c.cut X)) := by
  apply ScoreScale.Reads.sum
  intro v _
  have hr := (z.join v).reads_sub_idx (p.join v) (fun i => (A i).red v (X i))
  rw [p.track, R.unit, one_mul] at hr
  exact (hr.congr fun i => by rw [(W i).unit, one_mul]).const_mul (wt v)

private theorem lower_deg (X) :
    z.Lower.deg X = a.deg X + ↑(z.change X) :=
  a.deg_modify_sum z.lower z.lower_fin z.support
    (fun v hv => (z.join v).eq (p.join v) (.of_forall (z.off hv))) X

private theorem upper_deg (i X) :
    (z.Upper i).deg X = (A i).deg X + ↑(z.delta i X) :=
  (A i).deg_modify_sum (z.upper i) (z.upper_fin i) z.support (fun _ hv => z.off hv i) X

variable [∀ i, (W i).Sound]

theorem fits : s.FitsBundle z.Upper where
  vol := p.fits.vol
  mass := (p.fits.mass.add (z.reads (fun i => ⊤)).bound).congr fun i => by
    have e := (z.upper_deg i ⊤).symm
    rw [(A i).deg_top, (z.Upper i).deg_top, ← WithBot.coe_add] at e
    exact WithBot.coe_eq_coe.mp e
  upper := by
    obtain ⟨g,hg,hu⟩ := p.fits.upper
    refine ⟨_,hg.add z.loss_bound,hu.mono fun i hi X => ?_⟩
    rw [z.upper_deg, WithBot.coe_add]
    exact add_le_add (hi X) (WithBot.coe_le_coe.mpr (z.delta_le i X))

omit [∀ i, (W i).Sound] in
theorem recover :
    Relax (z.Upper.Cap c) z.Lower.deg p.bias := by
  constructor
  · rintro _ t ⟨X,rfl,h⟩
    have cap : A.Cap c (c.cut X) (t - z.change (c.cut X)) := by
      refine ⟨X,rfl,BundleFam.scores_of_deg (h.2.sub (z.reads X)) ?_⟩
      filter_upwards [h.1] with i hi
      rw [sub_eq_add_neg, WithBot.coe_add, ← hi.price, z.upper_deg, add_assoc,
        ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, add_zero]
    rw [z.lower_deg]
    refine le_trans ?_ (add_le_add_left (p.relax.lower cap) _)
    rw [← WithBot.coe_add]; exact WithBot.coe_le_coe.mpr (by linarith)
  · intro y t e
    rw [z.lower_deg] at e
    have e' : a.deg y = ↑(t - z.change y) := by
      rw [sub_eq_add_neg, WithBot.coe_add, ← e, add_assoc, ← WithBot.coe_add,
        add_neg_cancel, WithBot.coe_zero, add_zero]
    obtain ⟨X,rfl,h⟩ := p.relax.attain e'
    refine ⟨X,rfl,?_⟩
    rw [show t+p.bias = t-z.change (c.cut X)+p.bias+z.change (c.cut X) by ring]
    refine BundleFam.scores_of_deg (h.2.add (z.reads X)) ?_
    filter_upwards [h.1] with i hi
    rw [z.upper_deg, WithBot.coe_add, hi.price]

end Alter

variable [∀ i, (W i).Sound]

def modify (p : P.Pass A a c h) (z : p.Alter) : P.Pass z.Upper z.Lower c h where
  fits := z.fits
  join := z.join
  track := p.track
  bias := p.bias
  relax := z.recover

def Pair.modify (r : p.Pair q) (x : p.Alter) (y : q.Alter) :
    (p.modify x).Pair (q.modify y) :=
  Pass.modify r (x.prod y r)

end PortalFrame.Pass

end OAI.NumberTheory.ShaFiniteness
