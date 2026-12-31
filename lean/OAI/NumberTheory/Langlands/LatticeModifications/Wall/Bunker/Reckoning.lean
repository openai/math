module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.Lease

/-!
# Varying the accounts

On a fixed estate we can change the payments, leak certificates
and gross yields by changing the ledger.
If the crop functionals converge on row tests, then at fixed
width and fees both gross and pay converge, and any fixed leak
eventually holds.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
open Filter Topology Farm Estate

variable {R : Roster} {S : Shape R} {B : Bunker S} {I : Type*}

structure Reckoning (f : Filter I) (seq : I → B.Ledger) (D : B.Ledger) : Prop where
  eventually_paid : ∀ᶠ n in f, (seq n).Paid
  paid : D.Paid
  mass (i ls) (test : (B.M i).param.Touch → ℝ) :
    Tendsto (fun n => ∑ k, test (((seq n).crop i).row k) * ((seq n).crop i).mass ls k)
      f (𝓝 (∑ k, test ((D.crop i).row k) * (D.crop i).mass ls k))

namespace Reckoning

variable {f : Filter I} {seq : I → B.Ledger} {D : B.Ledger} (h : Reckoning f seq D)
include h

lemma load (i L) (test : (B.M i).param.Touch → ℝ) :
    Tendsto (fun n => ∑ k, test (((seq n).crop i).row k) * ((seq n).crop i).load L k)
      f (𝓝 (∑ k, test ((D.crop i).row k) * (D.crop i).load L k)) := by
  unfold Crop.load
  rw [h.paid.dim]
  apply (h.mass ..).congr'
  filter_upwards [h.eventually_paid] with n p
  rw [p.dim]

lemma delta (i t L d e) :
    Tendsto (fun n => ((seq n).crop i).delta t L d e)
      f (𝓝 ((D.crop i).delta t L d e)) := by
  unfold Crop.delta
  let ls k :=
    List.replicate (B.dim - k) (L - (B.M i).cl d) ++ List.replicate k (L - (B.M i).cl e)
  have g := tendsto_finsetSum (Finset.range (B.dim + 1))
    (fun k _ => h.mass i (ls k) (fun x => t * x.eval (e-d)))
  rw [h.paid.dim]
  apply (g.div_const _).congr'
  filter_upwards [h.eventually_paid] with n p
  rw [p.dim]

lemma excess (i d e L) :
    Tendsto (fun n => overhead (seq n) i d e L) f (𝓝 (overhead D i d e L)) := by
  simpa [overhead,Finset.sum_filter] using
    h.load i L (fun x => if x.eval d < x.eval e then 1 else 0)

variable {σ : Type} {E : B.Estate σ}

lemma leak {x a b r} (p : (E.orchard D).leak x a b r) :
    ∀ᶠ n in f, (E.orchard (seq n)).leak x a b r := by
  obtain ⟨i,d,e,P,k,hd,he,p,q,r',s,t,u⟩ := p
  filter_upwards [((h.excess i d e P).const_mul _).eventually (gt_mem_nhds u)] with n hn
  exact ⟨i,d,e,P,k,hd,he,p,q,r',s,t,hn⟩

variable (s : E.Sound)
include s

lemma pay (x) {a} (ha : a ∈ (E.orchard D).costs) :
    Tendsto (fun n => (E.orchard (seq n)).pay x a)
      f (𝓝 ((E.orchard D).pay x a)) := by
  obtain ⟨i,d,rfl⟩ := s.toPolicy.toFiltered.mem_costs.mp ha
  rw [s.pay h.paid]
  apply (h.delta ..).congr'
  filter_upwards [h.eventually_paid] with n p
  exact (s.pay p ..).symm

lemma gross (x) :
    Tendsto (fun n => (E.orchard (seq n)).gross x)
      f (𝓝 ((E.orchard D).gross x)) := by
  obtain ⟨i⟩ := s.inhabited
  rw [s.gross h.paid i]
  have q := h.load i (E.L i x) (fun _ => 1)
  simp only [one_mul] at q
  apply q.congr'
  filter_upwards [h.eventually_paid] with n p
  exact (s.gross p ..).symm

end Reckoning
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
