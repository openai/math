module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Honor
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Coin

/-!
# Calling in the warrant: toll and coverage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign
open Filter Set Sampling Wall AG

universe u v
open _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {B : Type} [Fintype B] [DecidableEq B]
  {I : Type u} {U : UFrame I}
  {Q : Shape (l.roster B)} {C : Scene Q l.field}

variable {O : Layer Q} {M : Farm O}
  {A : Type v} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]

attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

variable {s : Statute M C}
  {r : Station I l y} {a : Badges} {v : Viewport U}
  {P : Surface (U.Sky (r.poses a)) A}
  {w : Watcher r.v Q} {hv : w.view.Views a.slots}
  {L : EPicR M.special.gd} {N : Layout l y a.slots}

local notation "Wd" => s.ward r U a w hv L
local notation "In" => r.Inlet U a (w.side hv)
local notation "Ab" => r.Abroad U a
local notation "Owl" => w.roll r a hv C (ordinary l B)
local notation "Portion" => fun state => w.wharf r a hv rfl C (ordinary l B) state N v P



section
variable {f : Lens C}

namespace Statute.Proper

variable (h : s.Proper) (hf : s.pass L f)
include h hf

lemma scope (d e) :
    ∃ c, f.Steady c ∧ (s.post d).Regular C.ball c ∧ (s.post e).Regular C.ball c := by
  obtain ⟨a,ha⟩ := h.steady hf
  obtain ⟨b,hb⟩ := h.regular d
  obtain ⟨c,hc⟩ := h.regular e
  refine ⟨max a (max b c), ⟨ha.harbor, ha.bounded, fun x y p => ha.plateau x y ?_⟩,
    {hb with plateau := ?_}, {hc with plateau := ?_}⟩
  · exact Scene.Near.mono p (Shape.Depths.const_mono (le_max_left ..))
  · exact fun _ he => hb.plateau _ ((le_max_left ..).trans ((le_max_right ..).trans he))
  · exact fun _ he => hc.plateau _ ((le_max_right ..).trans ((le_max_right ..).trans he))

omit [Ranked A] [Lowers A] [OrderBot A]

lemma validates (cash : LiveCash r a v P w hv f)
    (act : N.Active r.v0.tariff U r.v)
    {T ω} (sale : Sale T ω) {d e} {t : ℝ} (ht : 0 < t)
    (flash : f.Flashes T (s.post d) (s.post e) t) :
    ((Portion) .ord).TollLaw (pier T) (s.post d).atD (s.post e).atD t :=
  let ⟨_,hc,hd,he⟩ := h.scope hf d e
  cash.toll _ _ _ _ _ ht N act hc hd he (h.trap hf d) sale.ball flash


lemma validates_long (cash : LongCash r a v P w hv f)
    (act : N.Active r.v0.tariff U r.v)
    {T ω} (sale : Sale (C := C) (patch := (l.setting B).plaques) T ω)
    (flash : ∃ ξ > 0, ∀ A : ℝ, ∃ K : ℝ, A < K ∧
        f.Shot T (fun _ _ => K) (fun _ _ => 0) 1 1 ξ 0)
    {H : ℝ} (high : 0 < H) :
    ((Portion) .deep).TollLaw (pier T) (fun _ _ => H) 0 1 := by
  obtain ⟨_,hc⟩ := h.steady hf
  obtain ⟨_,xp,p⟩ := flash
  refine cash.toll _ _ _ _ xp high N act hc sale.ball ?_
  intro R
  obtain ⟨K,big,shot⟩ := p R
  exact ⟨K,big,h.post_flat K ▸ h.trap hf (s.flat K),shot⟩
end Statute.Proper

namespace Statute.Warrant
variable (h : s.Warrant r a v P w hv L)
include h

lemma widened {D} (good : w.Sound r U a hv D) (x d) :
    P.Covers x D ((Wd).fee d) ↔ P.Covers x In ((Wd).fee d) := by
  refine ⟨fun p => ?_,fun p => p.subdomain good.sub⟩
  obtain ⟨b,bp,sub⟩ := good.below
  obtain ⟨_,hf,k⟩ := h.eligible
  obtain ⟨_,hc,hd,_⟩ := h.proper.scope hf d d
  exact (h.proper.deal .ord ..).mp (k.cash.fill _ _ _ bp hc hd (h.proper.trap hf d) _
    ((h.proper.deal (.depth b) ..).mpr (p.subdomain sub)))


variable [HaveLayout] [HaveLandings]

lemma richIn : P.Rich In := by
  obtain ⟨_,hf,k⟩ := h.eligible
  obtain ⟨_,act⟩ := activeLayout k.valid
  obtain ⟨J,wk,big⟩ := h.proper.cushion L
  obtain ⟨_,sale,all⟩ := h.proper.all J wk 1 one_pos
  rw [← owl_in (C := C)]
  refine (k.bankable (hv := hv) (ha := rfl) act k.sees
    (L := ordinary l B) (s := .ord)).rich_of_toll sale.sells ?_
  intro H _
  have ok : (1 : ℝ) • J - (L - M.cl (s.flat H)) ∈ M.special.gd.weak := by
    rwa [one_smul,flat_cl,sub_zero]
  have valid := h.proper.validates hf k.cash act sale one_pos
    (all _ _ hf _ 0 1 one_pos ok)
  rw [h.proper.post_flat,h.proper.post_zero] at valid
  exact ⟨1,zero_le_one,valid⟩

lemma settled {D} (good : w.Sound r U a hv D) :
    (Wd).tab P D = (Wd).tab P In := by
  funext d
  have pay := (h.richIn.subset good.sub).forms
    ((h.proper.ready (L := L) (w := w) (hv := hv) good.isOpen).soft d)
  exact eq_of_forall_ge_iff fun x => pay.le_iff.trans ((h.widened good x d).trans
    (h.richIn.forms ((h.proper.ready (r.isOpen_inlet ..)).soft d)).le_iff.symm)
end Statute.Warrant


namespace Statute.LongWarrant
variable [HaveLayout] [HaveLandings]

lemma richAb (h : s.LongWarrant r a v P w hv L) : P.Rich Ab := by
  obtain ⟨_,hf,k⟩ := h.eligible
  obtain ⟨_,act⟩ := activeLayout k.valid
  obtain ⟨J,wk,big⟩ := h.proper.cushion L
  obtain ⟨_,sale,all⟩ := h.long.long J wk 1 one_pos
  rw [← owl_ab (C := C) (w := w) (hv := hv)]
  exact (k.bankable (w := w) (hv := hv) (ha := rfl) act k.sees
    (L := ordinary l B) (s := .deep)).rich_of_toll sale.sells
    fun _ high => ⟨1,zero_le_one,h.proper.validates_long hf k.cash act sale (all _ _ hf big) high⟩
end Statute.LongWarrant

end

variable [HaveLandings]

lemma Treasurer.tail_exact (tre : Treasurer r a v P)
    (act : N.Active r.v0.tariff U r.v) (hc : w.view.Sees r.v0 C)
    {state : Sounding} (rich : P.Rich ((Owl state).country U))
    {h g : (l.setting B).D → C.Strings → ℝ} (cap : Capped h)
    {x} (paid : (Owl state).Strikes P x g)
    {bill : ℝ}
    (buy : ∀ ε > 0, ∃ T, Sale (patch := (l.setting B).plaques) T (Q.dim.factorial * bill + ε) ∧
      ((Portion) state).TollLaw (pier T) h g 1) :
    TailLE ((Owl state).bid P h) x (r.s0.sigma a * bill) := by
  intro z zp
  let k := factor r a a.slots
  let f (ε : ℝ) := z * (k * 1 ^ Q.dim * (Q.dim.factorial * bill + ε))
  have fee : z * (r.s0.sigma a * bill) = f 0 := by
    unfold f k factor
    rw [card_pegboard hv hc,one_pow,mul_one,add_zero,← mul_assoc (_ / _) _ bill,
      div_mul_cancel₀ _ (by positivity)]
  rw [fee]
  have cont : Continuous f := by unfold f; fun_prop
  apply ge_of_tendsto (cont.continuousWithinAt (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with e he
  obtain ⟨_,sale,law⟩ := buy e he
  exact law.tail (tre.bankable act hc) sale.sells cap zero_le_one paid rich z zp


variable [HaveLayout]

namespace Statute.Warrant

lemma locally (h : s.Warrant r a v P w hv L)
    {D} (good : w.Sound r U a hv D) : (Wd).Local P D := by
  intro d e J eligible
  obtain ⟨_,hf,k⟩ := h.eligible
  obtain ⟨_,act⟩ := activeLayout k.valid
  have rich : P.Rich ((Owl .ord).country U) := by rw [owl_in]; exact h.richIn
  rw [h.settled good, ← h.proper.bid_in h.richIn d, ← h.proper.bid_in h.richIn e]
  apply tail_of_lower (Registry.bid_finite_tail rich (h.proper.cap d))
  intro m mp
  rw [Registry.lower_bid rich (h.proper.cap d) mp.le]
  refine k.toTreasurer.tail_exact act k.sees rich ((h.proper.cap d).drop m)
    (Registry.strikes_bid rich (h.proper.cap e)) ?_
  intro ε ep
  obtain ⟨_,sale,flash⟩ := h.proper.sel hf d e J eligible m ε mp ep
  rw [h.proper.shave_post] at flash
  have valid := h.proper.validates hf k.cash act sale one_pos flash
  rw [← h.proper.shave_post] at valid
  exact ⟨_,sale,valid⟩

lemma settles (h : s.Warrant r a v P w hv L)
    (D) (good : w.Sound r U a hv D) :
    (Wd).Upper P D ∧ (Wd).Local P D ∧ (Wd).tab P D = (Wd).tab P (r.Home U a) :=
  ⟨⟨h.proper.ready good.isOpen,h.richIn.subset good.sub,
    fun _ _ _ wk big => h.locally good _ _ fun _ _ =>
      ⟨Farm.mild_of_weak wk _,Farm.mild_of_weak big _⟩⟩,h.locally good,
   (h.settled good).trans (h.settled (w.home ..)).symm⟩
end Statute.Warrant


namespace Statute.LongWarrant
lemma settles (h : s.LongWarrant r a v P w hv L) :
    P.Rich Ab ∧
    ∀ J, J ∈ M.special.gd.weak → J - L ∈ M.special.gd.weak → ∀ H : ℝ,
      TailLE (P.env Ab (fun _ => H)) ⊥ (r.s0.sigma a * s.crop.gross J) := by
  refine ⟨h.richAb,?_⟩
  intro J wk big H
  obtain ⟨_,hf,k⟩ := h.eligible
  obtain ⟨_,act⟩ := activeLayout k.valid
  have rich : P.Rich ((Owl .deep).country U) := by rw [owl_ab]; exact h.richAb
  obtain ⟨m,hm⟩ := exists_gt (max H 0)
  rw [← owl_ab (w := w) (hv := hv) (C := C), ← Registry.bid_const rich]
  refine TailLE.le ?_ (Registry.bid_mono rich (.const m)
    (fun _ _ => (le_max_left ..).trans hm.le)) le_rfl
  refine k.toTreasurer.tail_exact act k.sees rich (.const m) (Registry.strikes_free le_rfl) ?_
  intro ε ep
  obtain ⟨_,sale,all⟩ := h.long.long J wk ε ep
  exact ⟨_,sale,h.proper.validates_long hf k.cash act sale (all _ _ hf big)
    ((le_max_right ..).trans_lt hm)⟩
end Statute.LongWarrant
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
