module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Passage
import OAI.NumberTheory.Langlands.LatticeModifications.CrownVault

/-!
# Share delivery and income

Charges the vertical award via Glow.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce


open Wall Ordnance AG Filter _root_.Topology

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p}

namespace Hall
variable {h : Hall u l}
namespace Day
open Crochet Insertion
variable [Serre.Available.{0}] {d : h.Day}
namespace Packet
namespace Sale

variable {n : d.Bir} {a : d.Packet} {s : a.Sale} {x : h.Blaze} {H v δ : ℝ}
  (g : s.Ready x n H v δ)
namespace Ready
include g

lemma currency : 0 < d.θ * s.c := mul_pos d.D.A.positive g.pos

private lemma hit {ap} (hp : d.Piano n ap)
    (p : h.q.Pair) {z : s.Y.Fingers} (hz : z ∈ s.f.hall)
    (read : ∀ e b, n.tells s.Y e b → d.quote' z e = b.height (wires p) (label p)) :
    s.m.Hit (d.θ*s.c) p := by
  have charge := g.ticket.hit z hz
  obtain ⟨es,tells,eq⟩ := g.ticket.well.tells

  let cost := s.m.τ * (d.θ*s.c)
  have total : (a.r.length+1 : ℝ) * cost = d.θ * (s.τ*s.c) := by
    change _ * ((s.τ / _) * _) = _
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]
    ring
  have tp : 0 < cost :=
    pos_of_mul_pos_right (by rw [total]; exact mul_pos d.D.A.positive g.ticket.well.admissible.1)
      (by positivity)

  obtain ⟨i,hi⟩ : ∃ i, cost < d.quote' z (es i) := by
    by_contra! ne
    have : d.θ * (s.τ * s.c) ≤ ∑ _ : Fin a.r.length, cost := by
      rw [← charge,eq,map_sum,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => ne i
    rw [← total, Finset.sum_const, Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,add_mul,one_mul] at this
    exact tp.not_ge (by simpa using this)

  rw [read _ _ (tells i)] at hi
  exact ⟨i,(hp.valid (tells i)).hit tp.le hi⟩

omit g [GenericKit] [VelocityKit] [Serre.Available] in
private lemma stay {V : Type*} (t : Tip V) (e : V → ℝ) :
    ∀ᶠ f in 𝓝 e, ¬ (t.map e).Flat → ¬ (t.map f).Flat := by
  by_cases h : (t.map e).Flat
  · exact .of_forall fun _ he => (he h).elim
  have o : IsOpen {f : V → ℝ | ¬ (t.map f).Flat} :=
    let c := continuous_apply (A := fun _ => ℝ) (ι := V)
    ((isClosed_eq (c t.apex) (c t.shallow)).inter
      (isClosed_eq (c t.apex) (c t.deep))).isOpen_compl
  filter_upwards [o.mem_nhds h] with f hf _ using hf

private abbrev share (s : a.Sale) (k : s.b.knot) (e : s.Y.Notes → ℝ) :=
  (e s.f.top - e (s.f.tip k).apex) / (d.θ * s.c)

private lemma share_touch (k : s.b.knot) (z : s.Y.Fingers) (hz : z ∈ s.f.hall) :
    share s k (d.quote' z) =
      ∑ j ∈ k.paid, (s.b.grid a.w s.c (s.r.drop z)).bid j := by
  rw [share, quote', ← mul_sub, g.ticket.matches'.share k z hz, ← mul_assoc]
  exact mul_div_cancel_left₀ _ g.currency.ne'

variable {ap : Aperture (h.g.shape h.g.base)}
    (hp : d.Piano n ap) (pass : d.Passage n)
include hp pass

private lemma taste (m) (k : s.b.knot) :
    Taste a.w s.c (d.Aroma a.X s.m s.c) k (s.roast x m).hall
      ((s.roast x m).region k) (fun t => share s k (d.bill s.on x.Q t)) := by
  let r := s.roast x m
  refine ⟨r.halls,r.attends k,fun t ht ε hε => ?_⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ht
  let e := d.bill s.on x.Q t
  have c : Continuous fun f => |share s k e - share s k f| := by
    unfold share; fun_prop
  have cost := (c.tendsto e).eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [pass.steps s.r s.on x.Q t
    (cost.and ((stay (s.f.tip i) e).and (stay (s.f.tip k) e)))] with y
  rintro ⟨p,z,-,⟨c',i',k'⟩,read,smell⟩
  have hz : z ∈ s.f.region i := fun flat =>
    i' hi.2 (flat.also (d.θ * ·))
  have hall : z ∈ s.f.hall := Set.mem_iUnion.mpr ⟨i,hz⟩
  refine ⟨_,smell _ _ (g.hit hp p hall read),
    Baste.hit (g.ticket.matches'.active i z hz), ?_, ?_⟩
  · intro hk
    exact g.ticket.matches'.active k z fun flat => k' hk.2 (flat.also (d.θ * ·))
  · rw [← g.share_touch k z hall]
    exact c'

lemma earn (k : s.b.knot) :
    (s.roast x (d.θ*s.c)).Earns (h.tone x.P) (h.tone x.Q) k δ (d.θ*s.κ) H := by
  let m := d.θ*s.c
  change (s.roast x m).Earns _ _ _ _ _ _
  obtain ⟨low,high,price,lo,hi⟩ := g.serves k _ _ _ (g.taste hp pass m k)
  have eq t :
      (s.roast x m).share k t = d.θ*s.c * share s k (d.bill s.on x.Q t) + m := by
    let e := d.bill s.on x.Q t
    change e s.f.top + m - e (s.f.tip k).apex = _ * share s k e + m
    rw [share, mul_div_cancel₀ _ g.currency.ne']
    ring
  refine ⟨low,high,price,fun t ht => ?_,fun t ht => ?_⟩
  · rw [eq]; exact lo t ht
  · rw [eq, show δ^2 * (d.θ * s.κ) = δ^2 * s.b.κ * (d.θ * s.c) by unfold Sale.κ; ring]
    exact hi t ht

omit hp pass in
private lemma bound (z : s.Y.Fingers) :
    d.quote' z s.f.top ≤ H/2 ∧ d.quote' z s.cap ≤ H/2 := by
  have pos := d.D.A.positive.le
  have b : d.quote' z (s.r.transplant.fee a.e) ≤ H/4 := by
    rw [quote', s.r.eval_drop]
    exact g.tiny _
  rw [show H/2 = H/4 + H/4 by ring]
  constructor
  · refine (mul_le_mul_of_nonneg_left (g.ticket.bound z) pos).trans ?_
    rw [mul_add]; exact add_le_add b g.short
  · rw [quote',Sale.cap,map_add,map_smul,smul_eq_mul,mul_add]
    exact add_le_add b ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (g.ticket.well.range z).2 g.slope.le) pos).trans g.shallow)

lemma shine (tenor : d.Tenor) (hH : 0 < H)
    {E} (reflects : s.m.Reflects x.P (d.θ*s.c) E H) :
    Glow (h.tone x.P) E H v := by
  let w := d.ward s.on x.Q
  have att := pass.attests s.on x.Q
  have bound {t} (ht : t ∈ h.home) : w.fee s.f.top t ≤ H/2 ∧ w.fee s.cap t ≤ H/2 :=
    att.maintains (fun e => e s.f.top ≤ H/2 ∧ e s.cap ≤ H/2)
      ((isClosed_le (continuous_apply _) continuous_const).inter
        (isClosed_le (continuous_apply _) continuous_const)) g.bound ht
  have valid : s.f.Valid s.κ (s.r.chime (d.L a.on x.Q)) s.cap := g.ticket.valid
  have award := g.ticket.award
  have pull : s.r.chime (d.L a.on x.Q) = w.L :=
    d.k.pull_price s.r a.on s.on _
  rw [pull] at valid award
  refine glow (tenor.top x.P).rich (tenor.upper s.on x.Q)
    att (mul_pos g.pos g.stake) g.paid valid award ?_
    (fun _ ht => (bound ht).2.trans (half_le_self hH.le))
    (fun _ ht => (add_le_add (bound ht).1 g.short).trans (by linarith))
    (g.earn hp pass) ?_
  · have dim : w.C.dim = (h.g.shape h.g.base).dim := d.k.epoch.paid.dim _
    rw [dim]
    exact g.margin
  · intro t ht
    obtain ⟨k,_⟩ := Set.mem_iUnion.mp ht
    have taste := g.taste hp pass (d.θ*s.c) k
    refine reflects t (taste.home ht) ?_
    filter_upwards [taste.flavor t ht 1 zero_lt_one] with y
    rintro ⟨_,⟨p,hp,hit,-⟩,-⟩; exact ⟨p,hp,hit⟩

end Ready
end Sale
end Packet
end Day
end Hall
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
