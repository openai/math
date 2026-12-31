module

public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Treasury
public import OAI.NumberTheory.Langlands.LatticeModifications.Lumen
public import OAI.NumberTheory.Langlands.LatticeModifications.Written
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-!
# Treasury awards sponsor yaw
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH

open scoped Ac
open Filter
open scoped Topology

namespace MintProof

variable {N C : Ac} [Tensor N] [Abel C] [Measured C]
variable {G : Palet N C} {Y Z E P : N} {x : Spigot Y}

theorem post {p : Mor P (Y ⊗ₒ E)} (h : G.Reads E p x) (f : Mor Y Z) :
    G.Reads E (p ≫ₐ f ▷ₐ E) (x.post f) := by
  obtain ⟨w,hw,D,d,i,j,t⟩ := h
  refine ⟨w,hw,D,d,i,j,?_⟩
  simp only [Spigot.post, wr_seq, Mor.seq_assoc]
  have n := tAssoc_inv_nat f (aid E) (aid (w.carrier ⊗ₒ D))
  rw [tMap_aid] at n
  rw [raₐ% wr_seq_wl, ← raₐ% wl_seq_wr, n, raₐ% t]

theorem rated (h : x.Rotor G.rank) (f : Mor Y Z) :
    G.Rated (tUnit _) (G.wr (G.map f ⊤) _) (x.post f) := by
  obtain ⟨p,piso,r⟩ := Palet.reads_unit (G := G) h (.refl _)
  have k := (post r f).rated G.unit_rank
  rw [G.map_seq, G.map_top piso] at k
  rw [← G.map_wr, G.wr_top]
  exact k

end MintProof

open Supply PIT

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
  {x : Costume E S} {r : x.Treasury}

theorem mint_rated (a : x.Staffed) {b y A v} (m : r.mint b y A v)
    {p : Lamp x.B} (l : p.Lit) :
    l.palet.Rated (tUnit _) (p.wr ((p.eval.map (r.award b y A)).range) _) v := by
  obtain ⟨-,u,hu,rfl⟩ := m
  rw [← Mor.push_top]
  exact MintProof.rated (G := l.palet) (hu.map _ a.rank) _

private theorem plain_epi {B C : Ac} [Abel C] {X Y Z : B} {f : Mor X Y} (R : AF B C)
    (e : Y = Z) (l : Mor Y X) (s : l ≫ₐ f = aid _) :
    (R.map (castArrow rfl e f)).range = ⊤ := by
  subst Z
  change (R.map f).range = _
  apply top_unique
  have t := Mor.range_seq_le (R.map l) (R.map f)
  rwa [← R.map_seq, s, R.map_aid, Mor.range_aid] at t

theorem mint_full (a : x.Ready) (b : S.Record) (s : b.Sound)
    (book : Written b.tray (x.chart b).book (x.gear b))
    (real : r.Sound)
    {A} (h : A ⊆ b.tray.kit.tokens) (pl : A.Plain)
    {C : Ac} [Abel C] (R : AF x.B.N C) :
    (R.map (r.award b 0 A)).range = ⊤ := by
  rw [Costume.Treasury.award, real.free, Mor.aid_seq]
  have e : (x.chart b).book.v (b.tray.base A) = (x.gear b).v (deg A) :=
    (congrArg _ (pl.base _)).trans (book.page h pl).symm
  unfold Costume.bill Dust.Chart.bill
  erw [dite_eq_left e]
  exact plain_epi R e _ ((a.valid b s).quotient.split (s.names.base_sub h))

end OAI.NumberTheory.Langlands.LatticeModifications.KH
