module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Bank
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Separate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Trading
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic
import OAI.NumberTheory.Langlands.FuelProfit

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


structure Double (X Z L : Plate) (i : X.obj → L.obj) (k : Z.obj → L.obj) : Prop where
  fst : Emb X L i
  snd : Emb Z L k
  dis : Disjoint (i ⊤) (k ⊤)
  top : i ⊤ ⊔ k ⊤ = ⊤
  total : L.c.deg ⊤ = X.c.deg ⊤ + Z.c.deg ⊤

lemma Scene.Valid.double {S : Scene} (s : S.Valid) : Double S.X S.Z S.L S.iX S.iZ :=
  ⟨s.embX,s.embZ,disjoint_iff.mpr s.inf,s.sup,s.strict⟩

namespace Double

variable {X Z L : Plate} {i : X.obj → L.obj} {k : Z.obj → L.obj}
    (d : Double X Z L i k)

include d

lemma swap : Double Z X L k i :=
  ⟨d.snd,d.fst,d.dis.symm,(sup_comm ..).trans d.top,d.total.trans (add_comm ..)⟩

lemma sep : Separate L.c (i ⊤) (k ⊤) :=
  ⟨d.dis,d.fst.reg_top,d.snd.reg_top, fun {_} _ => by
    rw [d.top,Chart.d,d.total,Chart.d,Chart.d,d.fst.deg_top,d.snd.deg_top]
    rfl⟩

lemma disj x z : Disjoint (i x) (k z) := d.dis.mono (d.fst.mono le_top) (d.snd.mono le_top)

lemma rank x z : rk (i x ⊔ k z) = rk x + rk z := by
  rw [rank_sep (d.disj x z),d.fst.rank,d.snd.rank]

lemma rank_top : rk (⊤ : L.obj) = rk (⊤ : X.obj) + rk (⊤ : Z.obj) := by
  rw [← d.top,d.rank]

lemma cap x z : (i x ⊔ k z) ⊓ i ⊤ = i x := by
  rw [sup_comm];exact sup_cap (d.disj _ _).symm (d.fst.mono le_top)

lemma cap' x z : (i x ⊔ k z) ⊓ k ⊤ = k z := by
  rw [sup_comm]; exact d.swap.cap z x

lemma reg x z : L.c.reg (i x ⊔ k z) ↔ X.c.reg x ∧ Z.c.reg z := by
  rw [← d.fst.reg,← d.snd.reg]
  constructor
  · intro h
    constructor
    · rw [← d.cap x z];exact L.c.reg_inf h d.fst.reg_top
    · rw [← d.cap' x z];exact L.c.reg_inf h d.snd.reg_top
  · exact fun h => L.c.reg_sup h.1 h.2

lemma degree {x z} (hx : X.c.reg x) (hz : Z.c.reg z) :
    L.c.deg (i x ⊔ k z) = X.c.deg x + Z.c.deg z := by
  rw [← d.fst.degree x hx,← d.snd.degree z hz]
  have e := d.sep.sub (d.fst.mono (le_top (a := x))) (d.snd.mono (le_top (a := z)))
    ((d.fst.reg _).mpr hx) ((d.snd.reg _).mpr hz)
  apply LinearMap.ext
  intro u
  obtain ⟨b,hb,v⟩ := ST.cone.big (ST.a false) u
  have t := ST.cone.smul hb (interior_subset (ST.a false))
  have j := e.deg (interior_subset v)
  have l := e.deg t
  simp only [Chart.d,map_sub] at j l
  rw [LinearMap.add_apply]
  linarith

/-- Clamp along one summit. -/
lemma sup_split (u : L.obj) :
    ∃ x : X.obj, u ⊔ k ⊤ = i x ⊔ k ⊤ := by
  obtain ⟨x,ex⟩ := d.fst.onto ((u ⊔ k ⊤) ⊓ i ⊤) inf_le_right
  refine ⟨x,?_⟩
  rw [ex, inf_sup_assoc_of_le _ le_sup_right,d.top,inf_top_eq]

lemma call_le {V} (hv : V ∈ ST.K) (t) :
    (ledger L.c).call V t ≤ (ledger X.c).call V t + (ledger Z.c).call V t := by
  apply (L.c.raw hv).profit_le
  intro u hu
  obtain ⟨x,ex⟩ := d.sup_split u
  obtain ⟨z,ez⟩ := d.snd.onto (u ⊓ k ⊤) inf_le_right
  have rx : X.c.reg x := ((d.reg x ⊤).mp (ex ▸ L.c.reg_sup hu d.snd.reg_top)).1
  have rz : Z.c.reg z := (d.snd.reg z).mp (by rw [ez]; exact L.c.reg_inf hu d.snd.reg_top)
  have a := bill hv hu d.snd.reg_top
  rw [ex,← ez,d.snd.d V rz,d.snd.d V Z.c.reg_top] at a
  have b : L.c.d V (i x ⊔ k ⊤) = X.c.d V x + Z.c.d V ⊤ := by
    rw [Chart.d,d.degree rx Z.c.reg_top];rfl
  have s := rk_sup_add_rk_inf u (k ⊤)
  rw [ex,← ez,d.rank,d.snd.rank,d.snd.rank] at s
  apply le_trans _ (add_le_add ((X.c.raw hv).net_le rx t) ((Z.c.raw hv).net_le rz t))
  linarith [congrArg (t * ·) s]

lemma fuel_le {V} (hv : V ∈ ST.K) :
    L.c.w V ≤ X.c.w V + Z.c.w V := by
  rw [Ledger.value _ hv,Ledger.value _ hv,Ledger.value _ hv,
    ← (Ledger.valid _ hv).bill.liquid_add (Ledger.valid _ hv).bill]
  unfold liquid
  refine mul_le_mul' le_rfl (lintegral_mono (fun t => ENNReal.ofReal_le_ofReal ?_))
  have b : (ledger L.c).mean V = (ledger X.c).mean V + (ledger Z.c).mean V := by
    simp [ledger,Chart.d,d.total]
  have r : (ledger L.c).mass = (ledger X.c).mass + (ledger Z.c).mass := d.rank_top
  unfold Book.bill Book.put
  rw [b,r]
  linarith [d.call_le hv t,d.call_le hv (-t)]

end Double
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
